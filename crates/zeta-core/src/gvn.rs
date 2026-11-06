//! Global value numbering for derivations (opt-in).
//!
//! In this kernel a theorem is fully determined by two interned identifiers:
//! its proposition (`TermId`) and its hypothesis set (`HypSetId`).  The pair is
//! therefore a *value number*: two steps that produce the same pair produce the
//! same theorem, so the proof DAG is value-numbered for free.
//!
//! [`Gvn`] stores `value -> Thm`.  On a hit the kernel returns the stored
//! derivation instead of re-running the rule's sort gate, so a value that has
//! already been checked is never checked twice.
//!
//! This is a cache, not a new rule, and it cannot enlarge the trusted core: the
//! value it returns was produced by a kernel rule earlier in the same run.  It
//! is off unless [`crate::Kernel::enable_gvn`] is called.
//!
//! # Storage layout
//!
//! Closed derivations (`Γ = ∅`) are the overwhelming majority and their value is
//! just the proposition, so they live in a vector indexed by `TermId`.  That
//! makes the common lookup a bounds check and an array read, with no hashing at
//! all.  Open derivations (`assume` chains still being discharged) additionally
//! need their hypothesis set and go to a small hash map keyed by the packed
//! `(prop, hyps)` pair.
//!
//! # Two behaviours that change
//!
//! Both are diagnostics, not soundness conditions:
//!
//! * A step that would be *rejected* only because an earlier, unrelated step
//!   pinned a parameter to a conflicting sort is accepted, because the cached
//!   value was checked before that pinning.  The derivation itself stays valid;
//!   only the "one sort per parameter" diagnostic is weakened.
//! * The sort gate is not re-run on a hit, so a parameter's sort is not pinned a
//!   second time.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

use crate::kernel::Thm;
use crate::sort::Ty;
use crate::term::TermId;

/// Statistics for one GVN-enabled run.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct GvnStats {
    /// Theorem-producing rule calls that consulted the table.
    pub lookups: u64,
    /// Calls answered from the table without re-checking.
    pub hits: u64,
    /// Values inserted into the table.
    pub inserted: u64,
    /// Distinct values inserted into the current table.
    ///
    /// The tables are per script frame, so a session- wide total sums this over
    /// frames rather than deduplicating across them.
    pub distinct: usize,
    /// Sort-gate lookups.
    pub gate_lookups: u64,
    /// Sort-gate lookups answered by a memoized verdict.
    pub gate_hits: u64,
    /// `infer` calls answered from the subterm table.
    pub sort_hits: u64,
    /// `infer` calls that had to walk their subterm.
    pub sort_misses: u64,
}

impl GvnStats {
    /// Fraction of derivation lookups answered from the table, in `[0, 1]`.
    pub fn hit_rate(&self) -> f64 {
        ratio(self.hits, self.lookups)
    }

    /// Fraction of sort-gate calls answered from the table, in `[0, 1]`.
    pub fn gate_hit_rate(&self) -> f64 {
        ratio(self.gate_hits, self.gate_lookups)
    }

    /// Fraction of `infer` calls answered from the subterm table, in `[0, 1]`.
    pub fn sort_hit_rate(&self) -> f64 {
        ratio(self.sort_hits, self.sort_hits + self.sort_misses)
    }
}

fn ratio(part: u64, whole: u64) -> f64 {
    if whole == 0 {
        0.0
    } else {
        part as f64 / whole as f64
    }
}

/// A multiplicative hasher for packed `(prop, hyps)` keys.
///
/// The key is derived from two dense integer identifiers, so a full SipHash
/// would dominate the lookup it is supposed to make cheap.
#[derive(Default)]
struct PackedHasher(u64);

impl Hasher for PackedHasher {
    fn finish(&self) -> u64 {
        // finalizer from splitmix64: cheap and well mixed on dense inputs
        let mut z = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn write(&mut self, bytes: &[u8]) {
        // The map's keys are a single u64; this path is a safety net.
        for byte in bytes {
            self.0 = (self.0 ^ u64::from(*byte)).wrapping_mul(0x0100_0000_01B3);
        }
    }

    fn write_u64(&mut self, value: u64) {
        self.0 = self.0.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ value;
    }
}

type FastMap<K, V> = HashMap<K, V, BuildHasherDefault<PackedHasher>>;

/// A derivation store keyed by value number.
#[derive(Debug, Default)]
pub(crate) struct Gvn {
    /// Closed derivations, indexed by proposition.
    closed: Vec<Option<Thm>>,
    /// Number of occupied slots in `closed` (kept incrementally: scanning the
    /// vector on every insert would make filling it quadratic).
    closed_count: usize,
    /// Open derivations, keyed by `(prop, hyps)`.
    open: FastMap<u64, Thm>,
    /// Ground sorts by subterm.
    ///
    /// `infer` recurses over the term, and the same subterm is inferred again
    /// for every proposition that contains it.  A *ground* sort has no
    /// unification variable, so it is the same value whenever it is asked for;
    /// sorts that still contain a variable are not stored.  Entries created
    /// inside a rolled-back sort transaction are removed again (see
    /// `Kernel::rollback_sorts`), because a rollback also undoes the parameter
    /// pins the entry may have been derived from.
    sorts: Vec<Option<Ty>>,

    /// Propositions that have already passed the sort gate.
    ///
    /// The gate's verdict is a function of the proposition (plus the current
    /// parameter pins, which can only ever make it *stricter*), so only
    /// successes are recorded.  A hit therefore never accepts something the
    /// gate would reject on the proposition's own merits; it only skips
    /// re-deriving a verdict that is already known.
    gate_ok: Vec<bool>,
    stats: GvnStats,
}

impl Gvn {
    /// Looks up the value `(prop, hyps)`.
    pub(crate) fn lookup(&mut self, prop: TermId, hyps: u32) -> Option<Thm> {
        self.stats.lookups += 1;
        let found = if hyps == 0 {
            self.closed.get(prop.index()).copied().flatten()
        } else {
            self.open.get(&pack(prop, hyps)).copied()
        };
        if found.is_some() {
            self.stats.hits += 1;
        }
        found
    }

    /// Records a freshly checked value.
    pub(crate) fn insert(&mut self, prop: TermId, hyps: u32, thm: Thm) {
        let fresh = if hyps == 0 {
            let index = prop.index();
            if self.closed.len() <= index {
                self.closed.resize(index + 1, None);
            }
            if self.closed[index].is_none() {
                self.closed[index] = Some(thm);
                self.closed_count += 1;
                true
            } else {
                false
            }
        } else {
            self.open.insert(pack(prop, hyps), thm).is_none()
        };
        if fresh {
            self.stats.inserted += 1;
            self.stats.distinct = self.closed_count + self.open.len();
        }
    }

    /// Empties every table and the per-frame counters.
    pub(crate) fn clear(&mut self) {
        self.closed.clear();
        self.closed_count = 0;
        self.open.clear();
        self.sorts.clear();
        self.gate_ok.clear();
        self.stats = GvnStats {
            lookups: 0,
            hits: 0,
            inserted: 0,
            distinct: 0,
            gate_lookups: 0,
            gate_hits: 0,
            sort_hits: 0,
            sort_misses: 0,
        };
    }

    /// A memoized ground sort for `term`, if there is one.
    pub(crate) fn cached_sort(&mut self, term: TermId) -> Option<Ty> {
        match self.sorts.get(term.index()) {
            Some(Some(ty)) => {
                self.stats.sort_hits += 1;
                Some(ty.clone())
            }
            _ => {
                self.stats.sort_misses += 1;
                None
            }
        }
    }

    /// Stores a ground sort for `term`.
    pub(crate) fn cache_sort(&mut self, term: TermId, ty: &Ty) {
        let index = term.index();
        if self.sorts.len() <= index {
            self.sorts.resize(index + 1, None);
        }
        self.sorts[index] = Some(ty.clone());
    }

    /// Drops a memoized subterm sort (used when a transaction rolls back).
    pub(crate) fn forget_sort(&mut self, term: TermId) {
        if let Some(slot) = self.sorts.get_mut(term.index()) {
            *slot = None;
        }
    }

    /// Whether `prop` already passed the sort gate.
    pub(crate) fn gate_passed(&mut self, prop: TermId) -> bool {
        self.stats.gate_lookups += 1;
        let passed = self.gate_ok.get(prop.index()).copied().unwrap_or(false);
        if passed {
            self.stats.gate_hits += 1;
        }
        passed
    }

    /// Records that `prop` passed the sort gate.
    pub(crate) fn mark_gate(&mut self, prop: TermId) {
        let index = prop.index();
        if self.gate_ok.len() <= index {
            self.gate_ok.resize(index + 1, false);
        }
        self.gate_ok[index] = true;
    }

    /// Current counters.
    pub(crate) fn stats(&self) -> GvnStats {
        self.stats
    }
}

fn pack(prop: TermId, hyps: u32) -> u64 {
    ((prop.index() as u64) << 32) | u64::from(hyps)
}
