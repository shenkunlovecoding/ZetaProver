//! The trusted kernel.
//!
//! # Trust boundary
//!
//! This module is the only place where a [`Thm`] can be created.  A `Thm` has
//! private fields, is not constructible outside this module and contains no
//! public constructor, so code outside `zeta-core` cannot forge
//! `⊢ anything`.  Every rule below either
//!
//! 1. is an axiom schema (sound by assumption — see `docs/trust.md`), or
//! 2. derives its conclusion from theorems that were already checked
//!    ([`Kernel::mp`], [`Kernel::rewrite`], [`Kernel::rewrite_at`],
//!    [`Kernel::forall_intro`]).
//!
//! The kernel never reduces, normalises or searches for a proof.  Its only
//! "search" is the deterministic tree walk of [`Kernel::rewrite`], which looks
//! for one syntactic occurrence of a proven left-hand side.  The only
//! unification in the trusted core is the sort reconstruction in
//! [`crate::sort`], which never rewrites a term.
//!
//! # Sort checking
//!
//! Terms carry no type tags.  Every proposition stored in a `Thm` is therefore
//! reconstructed against the intended simply typed signature of the vocabulary
//! ([`crate::sort`]) before the theorem value is created.  Ill-sorted
//! instances such as `natp (natp 0)` or `succ (natp 0)` are rejected with
//! [`ErrorKind::IllSorted`]; the AST stays untagged.
//!
//! # Terms and propositions
//!
//! Terms are hash-consed application trees (see [`crate::term`]).  There is no
//! separate type of propositions: a proposition is a term, conventionally of
//! the form `(= a b)`, `(→ p q)` or `(∀ p)`.  The kernel recognises those
//! shapes syntactically; its sort reconstruction supplies the typing.
//!
//! # Rule vocabulary
//!
//! Inference:
//!
//! * `mp(P, P → Q) = Q`
//! * `congr(a = b, x) = (a x = b x)`
//! * `rewrite(a = b, φ[a]) = φ[b]` (first occurrence, root-first left-to-right)
//! * `rewrite_at(a = b, φ[a], path) = φ[b]` (explicit occurrence)
//! * `forall_intro(p, x, p x) = ∀p` (eigenparameter `x` not occurring in `p`
//!   or in an open hypothesis)
//! * `ex_elim(p, x, q, ∃p, p x → q) = q` (eigenparameter `x` not occurring in
//!   `p`, in `q` or in an open hypothesis; shares the freshness check with
//!   `forall_intro`)
//! * `assume(P) = {P} ⊢ P`
//! * `deduct({P} ∪ Γ ⊢ Q, P) = Γ ⊢ P → Q`
//! * `close(∅ ⊢ P) = ⊢ P`
//!
//! Axiom schemas:
//!
//! * equality: reflexivity, symmetry, transitivity
//! * equivalence introduction and elimination:
//!   `(p → q) → (q → p) → (p = q)`,
//!   `(p = q) → (p → q)`, `(p = q) → (q → p)`
//! * combinators: `I`, `K`, `B`, `C`, `S`, `Φ`
//! * arithmetic: `natp 0`, `∀x. natp x → natp (succ x)`,
//!   `∀x. natp x → x + 0 = x`, the successor recursion equation
//!   `natp x → natp y → x + succ y = succ (x + y)`, multiplication with
//!   `a * 0 = 0`, `natp x → natp y → x * succ y = x + x * y` and `natp`
//!   closure, and the induction schema
//! * quantifier instantiation: `(∀p) → (p x)`; existential introduction:
//!   `(p x) → (∃p)`
//! * order: `≤` / `<` with reflexivity, zero, successor, transitivity,
//!   antisymmetry, successor congruence/reflection, the strict/weak bridge,
//!   addition monotonicity/cancellation and `¬(x < 0)`
//! * truncated subtraction: `a - 0 = a`, `0 - b = 0`,
//!   `succ a - succ b = a - b`, and `natp` closure
//! * conjunction: `p → q → (p ∧ q)`, `(p ∧ q) → p`, `(p ∧ q) → q`
//! * disjunction: `p → (p ∨ q)`, `q → (p ∨ q)`,
//!   `(p ∨ q) → (p → r) → (q → r) → r`
//! * weakening / Hilbert A1: `p → (q → p)`
//! * set theory (ZF/ZFC only): extensionality `ax_ext(a,b)`,
//!   empty set existence `ax_empty()`, pairing `ax_pair(a,b)`, union
//!   `ax_union(a)`, power set `ax_power(a)`, infinity `ax_infinity()`, and
//!   foundation `ax_foundation(a)`, each instantiated from a fixed
//!   I/K/B/C/S combinator template
//! * choice (ZFC only): `ax_choice(f)`, instantiated from a fixed
//!   I/K/B/C/S combinator template; rejected in PA and ZF before sort
//!   inference
//! * classical: excluded middle `p ∨ ¬p` — the only classical axiom; the script
//!   executor only admits it in files that declare `classical`
//!
//! Deduction is Hilbert-style but keeps the proof artifact flat: every
//! [`Thm`] carries an immutable, explicitly interned hypothesis set `Γ`.  There
//! is no mutable context, goal stack or tactic state; `deduct` removes one
//! hypothesis and wraps the conclusion in an implication, and `close` is the
//! only way to obtain a theorem with `Γ = ∅`.  See `docs/design.md`.

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

use crate::error::{Error, ErrorKind};
use crate::mode::{ModeBudget, ModeChecker};
use crate::sort::{SortCtx, SortError, Ty};
use crate::term::{Arena, AtomId, TermId};

/// Per-kernel scratch only. No search result survives a new query.
#[derive(Default)]
struct DagSearch {
    epoch: u32,
    seen: Vec<u32>,
    path: Vec<(TermId, usize)>,
}

impl DagSearch {
    /// Preorder DFS. A repeated node cannot contain the first match: its
    /// earlier occurrence was fully searched (arena edges point backwards).
    fn find(&mut self, arena: &Arena, roots: &[TermId], matches: impl Fn(TermId) -> bool) -> bool {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.seen.fill(0);
            self.epoch = 1;
        }
        self.path.clear();
        for &root in roots {
            let mut term = root;
            loop {
                if term.index() >= self.seen.len() {
                    self.seen.resize(term.index() + 1, 0);
                }
                if self.seen[term.index()] != self.epoch {
                    self.seen[term.index()] = self.epoch;
                    if matches(term) {
                        return true;
                    }
                    if let Some((_, args)) = arena.as_app(term) {
                        self.path.push((term, 0));
                        term = args[0];
                        continue;
                    }
                }
                let Some(next) = self.next_sibling(arena) else {
                    break;
                };
                term = next;
            }
        }
        false
    }

    fn next_sibling(&mut self, arena: &Arena) -> Option<TermId> {
        while let Some((parent, index)) = self.path.last_mut() {
            *index += 1;
            if let Some(&child) = arena.as_app(*parent).unwrap().1.get(*index) {
                return Some(child);
            }
            self.path.pop();
        }
        None
    }

    fn occurs(&mut self, arena: &Arena, roots: &[TermId], atom: AtomId) -> bool {
        self.find(arena, roots, |t| match arena.as_app(t) {
            Some((head, _)) => head == atom,
            None => arena.as_atom(t) == Some(atom),
        })
    }
}

static NEXT_KERNEL_ID: AtomicU64 = AtomicU64::new(1);

/// The background theory a [`Kernel`] instance serves.
///
/// The theory is fixed when the kernel is constructed.  `Pa` uses `Nat` as the
/// individual domain and exposes the arithmetic and `Φ` vocabulary; `Zf` and
/// `Zfc` use `Set` as the individual domain, enable membership `∈`, and reject
/// the PA-only arithmetic and `Φ` constants.  A single kernel never switches
/// theory; construct a separate kernel for each theory.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum Theory {
    /// Peano arithmetic (the default).
    #[default]
    Pa,
    /// Zermelo–Fraenkel set theory.
    Zf,
    /// Zermelo–Fraenkel set theory with choice; the only theory exposing
    /// [`Kernel::ax_choice`].
    Zfc,
}

impl Theory {
    /// The lowercase surface name of the theory: `pa`, `zf` or `zfc`.
    pub fn name(self) -> &'static str {
        match self {
            Theory::Pa => "pa",
            Theory::Zf => "zf",
            Theory::Zfc => "zfc",
        }
    }
}

impl fmt::Display for Theory {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// The constant vocabulary used by the built-in axioms.
///
/// These are ordinary terms; making them available publicly is safe because a
/// term by itself proves nothing.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Consts {
    /// `False`, the uninhabited proposition.
    pub falsity: TermId,
    /// `0`
    pub zero: TermId,
    /// `succ`
    pub succ: TermId,
    /// `+`
    pub plus: TermId,
    /// `*`
    pub mul: TermId,
    /// `=`
    pub eq: TermId,
    /// `→`
    pub imp: TermId,
    /// `∀`
    pub forall: TermId,
    /// `∃`
    pub exists: TermId,
    /// `≤`
    pub le: TermId,
    /// `<`
    pub lt: TermId,
    /// `-` (truncated subtraction)
    pub sub: TermId,
    /// `∨`
    pub or: TermId,
    /// `∧`
    pub and: TermId,
    /// `natp`
    pub natp: TermId,
    /// `I`
    pub comb_i: TermId,
    /// `K`
    pub comb_k: TermId,
    /// `B`
    pub comb_b: TermId,
    /// `C`
    pub comb_c: TermId,
    /// `S`
    pub comb_s: TermId,
    /// `Φ`
    pub comb_phi: TermId,
    /// `∈` (membership; a built-in constant in ZF/ZFC and an ordinary
    /// parameter in PA)
    pub mem: TermId,
    pub(crate) eq_head: AtomId,
    pub(crate) imp_head: AtomId,
    pub(crate) mem_head: AtomId,
}

/// Opaque snapshot of a kernel's parameter state, from [`Kernel::begin_frame`].
///
/// It restores what one script pinned about parameters.  Term interning and
/// hypothesis sets are not touched; the GVN value tables are emptied instead of
/// being restored (see [`Kernel::begin_frame`]).
#[must_use = "pass this frame to Kernel::end_frame to restore the parameter state"]
pub struct Frame {
    kernel: u64,
    depth: usize,
    parameters: usize,
    sort: crate::sort::SortMark,
}

/// One replay world: the canonical namespace binder atoms are minted in.
///
/// A world is one *elaboration instance* — a top-level script or one replay of
/// an imported module.  Binder placeholders (`λx. body`) take their atom from
/// the current world and a counter that restarts on entry, so replaying the same
/// module always produces the same atoms and therefore the same terms.
#[derive(Debug)]
struct World {
    key: String,
    tag: String,
    next: u32,
}

/// Index of an interned hypothesis set.  Index `0` is the empty set.
type HypSetId = u32;

/// A derivation `Γ ⊢ P` with an explicit, immutable hypothesis set `Γ`.
///
/// Values of this type can only be produced by kernel rules.  The fields are
/// private and there is no public constructor; `#![forbid(unsafe_code)]` rules
/// out transmuting one into existence.  Every proposition stored here has
/// passed the kernel's sort reconstruction.
///
/// A `Thm` is a *closed theorem* exactly when [`Thm::is_closed`] is true, i.e.
/// when `Γ = ∅`.  Rules that consume derivations union their hypothesis sets;
/// [`Kernel::deduct`] removes one hypothesis and [`Kernel::close`] rejects a
/// non-empty set.  The hypothesis set is interned in the owning [`Kernel`], so
/// `Thm` stays `Copy` and a theorem can never be detached from its hypotheses.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Thm {
    kernel: u64,
    prop: TermId,
    hyps: HypSetId,
}

impl Thm {
    /// The proved proposition, as a term.
    pub fn prop(&self) -> TermId {
        self.prop
    }

    /// Whether the derivation has no undischarged hypotheses (`Γ = ∅`).
    ///
    /// Only such a value is a theorem in the usual sense; the kernel's
    /// [`Kernel::close`] enforces the same condition at the API boundary.
    pub fn is_closed(&self) -> bool {
        self.hyps == 0
    }
}

impl fmt::Debug for Thm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Thm")
            .field("kernel", &self.kernel)
            .field("prop", &self.prop)
            .field("hyps", &self.hyps)
            .finish()
    }
}

/// A term interner plus the trusted inference rules.
///
/// Kernel instances are not cloneable and theorem values are tagged with the
/// instance that produced them.  The kernel also owns the persistent sorts of
/// *parameter* atoms (every non-reserved atom), so one parameter cannot be used
/// at two incompatible sorts inside one kernel.
pub struct Kernel {
    id: u64,
    theory: Theory,
    arena: Arena,
    consts: Consts,
    builtin_atoms: [AtomId; 22],
    sort: SortCtx,
    param_sorts: HashMap<AtomId, Ty>,
    /// Parameter atoms whose sort was created inside an open sort transaction.
    /// A rollback removes them again, so a rejected check cannot pin a
    /// parameter's sort.
    param_trail: Vec<AtomId>,
    /// Number of sort transactions currently open.  The journal is only trimmed
    /// once the outermost transaction commits.
    sort_depth: usize,
    /// Subterm sort-cache entries created inside the open sort transaction.
    /// A rollback drops them, because it also undoes the parameter pins they
    /// may have been derived from.
    sort_cache_trail: Vec<TermId>,
    /// Plain-mode, per-inference memo of ground sorts. A shared subterm can
    /// otherwise be expanded once per path back to the root. Only ground
    /// results are memoized: polymorphic returns may contain fresh variables.
    infer_memo: HashMap<TermId, Ty>,
    infer_depth: u32,
    /// Interned hypothesis sets; index `0` is the empty set.  Every set is
    /// stored sorted and deduplicated, so set equality is slice equality.
    hyp_sets: Vec<Arc<[TermId]>>,
    hyp_index: HashMap<Arc<[TermId]>, HypSetId>,
    search: DagSearch,
    /// Opt-in derivation store; `None` means GVN is off.  See [`crate::gvn`].
    gvn: Option<crate::gvn::Gvn>,
    /// GVN counters of frames that already ended.
    gvn_finished: crate::GvnStats,
    /// Canonical private atoms, keyed by `world/slot`.  Two replays of the same
    /// module therefore share parameter *and* binder atoms instead of minting
    /// fresh ones.
    canonical_atoms: HashMap<String, TermId>,
    /// Stack of open replay worlds (`begin_world`/`end_world`).
    worlds: Vec<World>,
}

impl Default for Kernel {
    fn default() -> Self {
        Self::new()
    }
}

impl Kernel {
    /// Creates an empty PA kernel with the standard vocabulary interned.
    pub fn new() -> Self {
        Self::with_theory(Theory::Pa)
    }

    /// Creates an empty kernel for `theory` with the standard vocabulary
    /// interned.
    ///
    /// The theory cannot be changed afterwards.  The vocabulary is interned in
    /// every theory; the sort gate decides which constants are available, so a
    /// PA-only name remains reserved in ZF/ZFC instead of turning into a free
    /// parameter, while `∈` remains an ordinary parameter in PA.
    pub fn with_theory(theory: Theory) -> Self {
        let mut arena = Arena::new();
        let falsity = arena.atom("False");
        let zero = arena.atom("0");
        let succ = arena.atom("succ");
        let plus = arena.atom("+");
        let mul = arena.atom("*");
        let eq = arena.atom("=");
        let imp = arena.atom("→");
        let forall = arena.atom("∀");
        let exists = arena.atom("∃");
        let le = arena.atom("≤");
        let lt = arena.atom("<");
        let sub = arena.atom("-");
        let or = arena.atom("∨");
        let and = arena.atom("∧");
        let natp = arena.atom("natp");
        let comb_i = arena.atom("I");
        let comb_k = arena.atom("K");
        let comb_b = arena.atom("B");
        let comb_c = arena.atom("C");
        let comb_s = arena.atom("S");
        let comb_phi = arena.atom("Φ");
        let mem = arena.atom("∈");

        let eq_head = arena.as_atom(eq).expect("`=` is atomic");
        let imp_head = arena.as_atom(imp).expect("`→` is atomic");
        let mem_head = arena.as_atom(mem).expect("`∈` is atomic");
        let consts = Consts {
            falsity,
            zero,
            succ,
            plus,
            mul,
            eq,
            imp,
            forall,
            exists,
            le,
            lt,
            sub,
            or,
            and,
            natp,
            comb_i,
            comb_k,
            comb_b,
            comb_c,
            comb_s,
            comb_phi,
            mem,
            eq_head,
            imp_head,
            mem_head,
        };
        let builtin_atoms = [
            arena.as_atom(falsity).expect("atom"),
            arena.as_atom(zero).expect("atom"),
            arena.as_atom(succ).expect("atom"),
            arena.as_atom(plus).expect("atom"),
            arena.as_atom(eq).expect("atom"),
            arena.as_atom(imp).expect("atom"),
            arena.as_atom(forall).expect("atom"),
            arena.as_atom(natp).expect("atom"),
            arena.as_atom(comb_i).expect("atom"),
            arena.as_atom(comb_k).expect("atom"),
            arena.as_atom(comb_b).expect("atom"),
            arena.as_atom(comb_c).expect("atom"),
            arena.as_atom(comb_s).expect("atom"),
            arena.as_atom(comb_phi).expect("atom"),
            arena.as_atom(exists).expect("atom"),
            arena.as_atom(le).expect("atom"),
            arena.as_atom(lt).expect("atom"),
            arena.as_atom(sub).expect("atom"),
            arena.as_atom(or).expect("atom"),
            arena.as_atom(mul).expect("atom"),
            arena.as_atom(and).expect("atom"),
            arena.as_atom(mem).expect("atom"),
        ];

        Self {
            id: NEXT_KERNEL_ID.fetch_add(1, Ordering::Relaxed),
            theory,
            arena,
            consts,
            builtin_atoms,
            sort: SortCtx::new(),
            param_sorts: HashMap::new(),
            param_trail: Vec::new(),
            sort_depth: 0,
            sort_cache_trail: Vec::new(),
            infer_memo: HashMap::new(),
            infer_depth: 0,
            hyp_sets: vec![Arc::from([])],
            search: DagSearch::default(),
            hyp_index: HashMap::new(),
            gvn: None,
            gvn_finished: crate::GvnStats::default(),
            canonical_atoms: HashMap::new(),
            worlds: Vec::new(),
        }
    }

    /// The standard constants.
    pub fn consts(&self) -> Consts {
        self.consts
    }

    /// The theory this kernel was constructed for.
    pub fn theory(&self) -> Theory {
        self.theory
    }

    /// Enters a replay world: binder atoms minted from now on are canonical for
    /// `key`, and are displayed as `name@tag`.
    ///
    /// `key` must identify the elaboration deterministically (a module's content
    /// digest, or `top` for a script); `tag` only affects trace text.
    pub fn begin_world(&mut self, key: &str, tag: &str) {
        self.worlds.push(World {
            key: key.to_owned(),
            tag: tag.to_owned(),
            next: 0,
        });
    }

    /// Leaves the innermost replay world.
    pub fn end_world(&mut self) {
        self.worlds.pop();
    }

    /// Interns a private atom for an imported parameter, canonically per module.
    ///
    /// `key` identifies the module instance (its content digest), `display` is
    /// the name used in trace output.  Repeated imports of the same module get
    /// the *same* atom. This preserves identity, not the atom’s sort constraints.
    pub fn canonical_scoped_atom(&mut self, key: &str, name: &str, display: &str) -> TermId {
        self.canonical_atom(key, &format!("param:{name}"), &format!("{name}@{display}"))
    }

    /// Interns `display` as an unregistered atom, once per `(world, slot)`.
    ///
    /// This is the primitive that makes replay deterministic: elaborating the
    /// same module twice must produce the same atoms, otherwise the terms are
    /// structurally equal but identity-distinct and nothing can be shared.
    fn canonical_atom(&mut self, world: &str, slot: &str, display: &str) -> TermId {
        let key = format!("{world}/{slot}");
        if let Some(term) = self.canonical_atoms.get(&key) {
            return *term;
        }
        let term = self.arena.scoped_atom(display);
        self.canonical_atoms.insert(key, term);
        term
    }

    /// Opens a parameter frame: everything a script may pin or bind about
    /// *parameters* is forgotten again by [`Kernel::end_frame`].
    ///
    /// A long-lived session reuses one kernel across scripts.  Free parameters
    /// are interned by name, so without a frame one script's `a : Nat` would be
    /// visible to the next script’s `a`. Interned terms and canonical atoms
    /// survive; checked replays must not outlive their parameter frame.
    pub fn begin_frame(&mut self) -> Frame {
        // The value tables do not survive a script boundary.  Elaboration
        // consults the sort state (`term_is_function` decides η-reduction), and
        // a cached value would otherwise come from a differently elaborated
        // *source* — same module, different term identity.
        self.gvn_close_frame();
        // Keep successful inner transactions from discarding undo records for
        // bindings of variables allocated before this frame.
        self.sort_depth += 1;
        Frame {
            kernel: self.id,
            depth: self.sort_depth,
            parameters: self.param_trail.len(),
            sort: self.sort.mark(),
        }
    }

    /// Closes the frame opened by [`Kernel::begin_frame`].
    ///
    /// Panics if the frame is not this kernel's innermost open frame.
    pub fn end_frame(&mut self, frame: Frame) {
        assert_eq!(frame.kernel, self.id, "frame belongs to another kernel");
        assert_eq!(
            frame.depth, self.sort_depth,
            "frames must close in LIFO order"
        );
        self.gvn_close_frame();
        self.sort_depth -= 1;
        self.rollback_sorts(frame.sort, frame.parameters, 0);
    }

    /// Folds the current frame's GVN counters into the run total and empties
    /// every table.
    fn gvn_close_frame(&mut self) {
        // Even nested frames flush the entire cache, including its undo log.
        self.sort_cache_trail.clear();
        let Some(gvn) = self.gvn.as_mut() else {
            return;
        };
        let stats = gvn.stats();
        self.gvn_finished.lookups += stats.lookups;
        self.gvn_finished.hits += stats.hits;
        self.gvn_finished.inserted += stats.inserted;
        self.gvn_finished.distinct += stats.distinct;
        self.gvn_finished.gate_lookups += stats.gate_lookups;
        self.gvn_finished.gate_hits += stats.gate_hits;
        self.gvn_finished.sort_hits += stats.sort_hits;
        self.gvn_finished.sort_misses += stats.sort_misses;
        gvn.clear();
    }

    /// Turns on global value numbering for derivations.
    ///
    /// Rules may reuse a live ground sort during validation, then look up
    /// `(prop, hyps)` to reuse an already-checked derivation.
    pub fn enable_gvn(&mut self) {
        self.gvn = Some(crate::gvn::Gvn::default());
    }

    /// GVN counters for the current frame plus every finished frame.
    ///
    /// The value tables are scoped to a frame (see [`Kernel::begin_frame`]), so
    /// a session reports the sum over the scripts it has checked.
    pub fn gvn_stats(&self) -> Option<crate::GvnStats> {
        self.gvn.as_ref().map(|gvn| {
            let mut total = self.gvn_finished;
            let current = gvn.stats();
            total.lookups += current.lookups;
            total.hits += current.hits;
            total.inserted += current.inserted;
            total.distinct += current.distinct;
            total.gate_lookups += current.gate_lookups;
            total.gate_hits += current.gate_hits;
            total.sort_hits += current.sort_hits;
            total.sort_misses += current.sort_misses;
            total
        })
    }

    /// Consults the derivation store.
    fn gvn_lookup(&mut self, prop: TermId, hyps: HypSetId) -> Option<Thm> {
        self.gvn.as_mut().and_then(|gvn| gvn.lookup(prop, hyps))
    }

    /// Records a freshly checked derivation.
    fn gvn_insert(&mut self, prop: TermId, hyps: HypSetId, thm: Thm) {
        if let Some(gvn) = self.gvn.as_mut() {
            gvn.insert(prop, hyps, thm);
        }
    }

    /// Whether the sort gate already accepted `prop` (GVN only).
    fn gvn_gate_passed(&mut self, prop: TermId) -> bool {
        self.gvn
            .as_mut()
            .map(|gvn| gvn.gate_passed(prop))
            .unwrap_or(false)
    }

    /// Interns an atom name.
    pub fn atom(&mut self, name: &str) -> TermId {
        self.arena.atom(name)
    }

    /// Creates an unregistered atom term for untrusted binder elaboration.
    ///
    /// The atom is not reachable by name: a later [`Kernel::atom`] with the
    /// same string creates a different term.  This lets bracket abstraction
    /// use collision-free bound-variable placeholders without reserving a
    /// surface-syntax prefix.
    pub fn fresh_atom(&mut self, hint: &str) -> TermId {
        let Some(world) = self.worlds.last_mut() else {
            // Outside a world (a hand-written driver) keep the old behaviour.
            return self.arena.fresh_atom(hint);
        };
        let index = world.next;
        world.next += 1;
        let key = world.key.clone();
        let display = format!("{hint}#{}.{index}", world.tag);
        self.canonical_atom(&key, &format!("binder:{hint}:{index}"), &display)
    }

    /// Creates an unregistered atom with the exact display name given.
    ///
    /// Import scoping uses this to give every imported script a private
    /// parameter namespace: the atom is unreachable by name and its persistent
    /// sort is tracked separately from any same-spelled atom of the importer,
    /// so loading a lemma can never pin the caller's parameters.  Display is
    /// untrusted and may therefore show the scope marker.
    pub fn scoped_atom(&mut self, name: &str) -> TermId {
        self.arena.scoped_atom(name)
    }

    /// Whether `name` is one of the fixed vocabulary constants.
    ///
    /// Every other atom name is a *parameter*: it receives a persistent sort
    /// variable and can be bound differently by each importing scope.  In PA,
    /// `∈` is not a constant name: old PA scripts may use it as an ordinary
    /// parameter.  In ZF/ZFC every vocabulary name, including the disabled
    /// PA-only ones, remains reserved so scoped import elaboration cannot turn
    /// a disabled constant into a free parameter.
    pub fn is_constant_name(&self, name: &str) -> bool {
        self.builtin_atoms.iter().any(|atom| {
            self.arena.atom_name(*atom) == name
                && !(self.theory == Theory::Pa && *atom == self.consts.mem_head)
        })
    }

    /// Recovers the exact atom term, including unregistered fresh atoms.
    /// Unlike looking up its display name, this preserves binder identity.
    pub fn atom_term(&mut self, atom: AtomId) -> TermId {
        self.arena.app_atom(atom, &[])
    }

    /// Builds the curried application `head(args...)`.
    pub fn app(&mut self, head: TermId, args: &[TermId]) -> TermId {
        self.arena.app(head, args)
    }

    /// Renders a term in canonical RPN list syntax.
    pub fn rpn(&self, term: TermId) -> String {
        self.arena.rpn(term)
    }

    /// Returns `(head, args)` if `term` is an application.
    pub fn as_app(&self, term: TermId) -> Option<(AtomId, &[TermId])> {
        self.arena.as_app(term)
    }

    /// Returns the atom identifier if `term` is atomic.
    pub fn as_atom(&self, term: TermId) -> Option<AtomId> {
        self.arena.as_atom(term)
    }

    /// Returns the name of an atom.
    pub fn atom_name(&self, atom: AtomId) -> &str {
        self.arena.atom_name(atom)
    }

    /// Returns the name of an atomic term.
    pub fn atom_name_of(&self, term: TermId) -> Option<&str> {
        self.arena.term_atom_name(term)
    }

    /// Checks that `term` is a well-sorted proposition.
    ///
    /// This is the same check every theorem-producing rule performs on its
    /// conclusion.  It is exposed so untrusted tooling (for example the
    /// `check` directive) can report a sort error before comparing terms.
    pub fn ensure_prop(&mut self, term: TermId) -> Result<(), Error> {
        match self.check_sorted_prop(term) {
            Ok(()) => Ok(()),
            Err(err) => Err(self.ill_sorted(term, err)),
        }
    }

    /// Returns whether `term` can be inferred to have an arrow sort.
    ///
    /// This is a **read-only query**: the sort substitution and the parameter
    /// sort table are always rolled back, whether inference succeeds or fails,
    /// so asking about a term never pins a later parameter sort.  Untrusted
    /// elaboration uses it to decide whether the η-reduction `B M I = M` is
    /// type-safe; an ill-typed `M` must keep the explicit `B M I` so the sort
    /// gate can reject the result.
    pub fn term_is_function(&mut self, term: TermId) -> bool {
        self.sort_probe(|kernel| match kernel.infer(term) {
            Ok(ty) => matches!(kernel.sort.resolve(&ty), Ty::Arrow(_)),
            Err(_) => false,
        })
    }

    /// Read-only query for the specialized Nat-to-Prop fork optimization.
    /// Both sorts must follow from inference, rather than being forced by the
    /// query. Unknown sorts use the general S abstraction instead.
    ///
    /// `Φ` is a PA-only combinator, so this optimization is disabled in every
    /// non-PA theory and the untrusted bracket layer falls back to I/K/B/C/S.
    pub fn term_is_nat_predicate_body(&mut self, body: TermId, param: TermId) -> bool {
        if self.theory != Theory::Pa {
            return false;
        }
        self.sort_probe(|kernel| match kernel.infer(body) {
            Ok(ty) if kernel.sort.resolve(&ty) == Ty::Prop => match kernel.infer(param) {
                Ok(ty) => kernel.sort.resolve(&ty) == Ty::Nat,
                Err(_) => false,
            },
            _ => false,
        })
    }

    // ------------------------------------------------------------------
    // internal helpers
    // ------------------------------------------------------------------

    /// Makes a closed derivation (`Γ = ∅`).
    fn make(&mut self, prop: TermId) -> Result<Thm, Error> {
        self.make_with(prop, 0)
    }

    /// Makes a derivation with an explicit interned hypothesis set.
    ///
    /// A value hit is not evidence of a sort. Check the gate first, just as
    /// for explicit domain constraints and mode-gated axioms.
    fn make_with(&mut self, prop: TermId, hyps: HypSetId) -> Result<Thm, Error> {
        if let Err(err) = self.check_sorted_prop(prop) {
            return Err(self.ill_sorted(prop, err));
        }
        if let Some(thm) = self.gvn_lookup(prop, hyps) {
            return Ok(thm);
        }
        let thm = Thm {
            kernel: self.id,
            prop,
            hyps,
        };
        self.gvn_insert(prop, hyps, thm);
        Ok(thm)
    }

    /// Makes a derivation whose proposition also constrains `param` to the
    /// current individual domain (`Nat` in PA, `Set` in ZF/ZFC).
    ///
    /// The explicit domain constraint and the final proposition check share one
    /// sort transaction: a failure rolls back every binding either check made,
    /// and a success commits both.  GVN lookups happen only after the explicit
    /// constraint has been validated, so a cached value can neither bypass the
    /// domain check nor be returned by a failed call.
    fn make_with_domain(
        &mut self,
        prop: TermId,
        hyps: HypSetId,
        param: TermId,
    ) -> Result<Thm, Error> {
        let domain = self.domain_sort();
        let result = self.sort_transaction(|kernel| {
            let param_ty = kernel.infer(param)?;
            kernel.sort.unify(&param_ty, &domain)?;
            if !kernel.gvn_gate_passed(prop) {
                kernel.check_prop_sort(prop)?;
            }
            Ok(())
        });
        if let Err(err) = result {
            return Err(self.ill_sorted(prop, err));
        }
        if let Some(thm) = self.gvn_lookup(prop, hyps) {
            return Ok(thm);
        }
        let thm = Thm {
            kernel: self.id,
            prop,
            hyps,
        };
        self.gvn_insert(prop, hyps, thm);
        Ok(thm)
    }

    /// Returns the canonical (sorted, deduplicated) slice for a hypothesis set.
    fn hyps(&self, id: HypSetId) -> &[TermId] {
        &self.hyp_sets[id as usize]
    }

    /// Interns a hypothesis set in canonical form.
    fn intern_sorted_hyps(&mut self, terms: &[TermId]) -> HypSetId {
        debug_assert!(terms.windows(2).all(|p| p[0] < p[1]));
        if terms.is_empty() {
            return 0;
        }
        if let Some(&id) = self.hyp_index.get(terms) {
            return id;
        }
        let id = self.hyp_sets.len() as HypSetId;
        let terms: Arc<[TermId]> = Arc::from(terms);
        self.hyp_sets.push(Arc::clone(&terms));
        self.hyp_index.insert(terms, id);
        id
    }

    /// Unions two hypothesis sets.
    fn union_hyps(&mut self, left: HypSetId, right: HypSetId) -> HypSetId {
        if left == right {
            return left;
        }
        if left == 0 {
            return right;
        }
        if right == 0 {
            return left;
        }

        let left_terms = self.hyps(left);
        let right_terms = self.hyps(right);
        let mut merged = Vec::with_capacity(left_terms.len() + right_terms.len());
        let (mut i, mut j) = (0usize, 0usize);
        while i < left_terms.len() || j < right_terms.len() {
            match (left_terms.get(i), right_terms.get(j)) {
                (Some(a), Some(b)) if a == b => {
                    merged.push(*a);
                    i += 1;
                    j += 1;
                }
                (Some(a), Some(b)) if a < b => {
                    merged.push(*a);
                    i += 1;
                }
                (Some(_), Some(b)) => {
                    merged.push(*b);
                    j += 1;
                }
                (Some(a), None) => {
                    merged.push(*a);
                    i += 1;
                }
                (None, Some(b)) => {
                    merged.push(*b);
                    j += 1;
                }
                (None, None) => break,
            }
        }
        self.intern_sorted_hyps(&merged)
    }

    /// Returns the undischarged hypotheses of a derivation.
    ///
    /// The empty slice means the derivation is a closed theorem.  A theorem
    /// from another kernel is rejected.
    pub fn hypotheses(&self, thm: &Thm) -> Result<&[TermId], Error> {
        self.check(thm)?;
        Ok(self.hyps(thm.hyps))
    }

    /// Whether `param` occurs in any hypothesis of `hyps`.
    fn occurs_in_hyps(&mut self, hyps: HypSetId, atom: AtomId) -> bool {
        self.search
            .occurs(&self.arena, &self.hyp_sets[hyps as usize], atom)
    }

    fn ill_sorted(&self, term: TermId, err: SortError) -> Error {
        Error::new(
            ErrorKind::IllSorted,
            format!(
                "ill-sorted proposition {}\n  {}",
                self.arena.rpn(term),
                err.message
            ),
        )
    }

    fn check(&self, thm: &Thm) -> Result<(), Error> {
        if thm.kernel == self.id {
            Ok(())
        } else {
            Err(Error::new(
                ErrorKind::ForeignTheorem,
                "theorem value belongs to a different kernel instance",
            ))
        }
    }

    fn imp(&mut self, a: TermId, b: TermId) -> TermId {
        self.arena.app(self.consts.imp, &[a, b])
    }

    fn eq_term(&mut self, a: TermId, b: TermId) -> TermId {
        self.arena.app(self.consts.eq, &[a, b])
    }

    fn forall(&mut self, p: TermId) -> TermId {
        self.arena.app(self.consts.forall, &[p])
    }

    fn exists(&mut self, p: TermId) -> TermId {
        self.arena.app(self.consts.exists, &[p])
    }

    fn le_term(&mut self, a: TermId, b: TermId) -> TermId {
        self.arena.app(self.consts.le, &[a, b])
    }

    fn lt_term(&mut self, a: TermId, b: TermId) -> TermId {
        self.arena.app(self.consts.lt, &[a, b])
    }

    fn mul_term(&mut self, a: TermId, b: TermId) -> TermId {
        self.app2(self.consts.mul, a, b)
    }

    fn sub_term(&mut self, a: TermId, b: TermId) -> TermId {
        self.arena.app(self.consts.sub, &[a, b])
    }

    fn or_term(&mut self, p: TermId, q: TermId) -> TermId {
        self.arena.app(self.consts.or, &[p, q])
    }

    fn and_term(&mut self, p: TermId, q: TermId) -> TermId {
        self.arena.app(self.consts.and, &[p, q])
    }

    fn app1(&mut self, f: TermId, x: TermId) -> TermId {
        self.arena.app(f, &[x])
    }

    fn app2(&mut self, f: TermId, x: TermId, y: TermId) -> TermId {
        self.arena.app(f, &[x, y])
    }

    /// Rejects the set-theory axioms outside ZF/ZFC.
    ///
    /// `∈` is an ordinary free parameter in PA, so the conclusion of a set
    /// axiom can be assigned a `Nat`-based sort there; the theory check is
    /// what keeps these axioms unavailable in PA.  It runs before any sort
    /// inference, so a failed call cannot bind any parameter or sort variable.
    fn require_set_theory(&self, axiom: &str) -> Result<(), Error> {
        if self.theory == Theory::Pa {
            Err(Error::new(
                ErrorKind::IllSorted,
                format!("set axiom `{axiom}` is not available in theory pa"),
            ))
        } else {
            Ok(())
        }
    }

    /// Rejects ZFC-only axioms outside `Theory::Zfc`.
    ///
    /// Like [`Kernel::require_set_theory`], this runs before any sort inference
    /// so a rejected call cannot bind a parameter or sort variable.
    fn require_zfc(&self, axiom: &str) -> Result<(), Error> {
        if self.theory == Theory::Zfc {
            Ok(())
        } else {
            Err(Error::new(
                ErrorKind::IllSorted,
                format!(
                    "choice axiom `{axiom}` is only available in theory zfc (current theory: {})",
                    self.theory
                ),
            ))
        }
    }

    // ------------------------------------------------------------------
    // fixed set-theory combinator templates
    // ------------------------------------------------------------------
    //
    // These are the exact terms produced by the untrusted bracket
    // abstraction in crates/zeta-syntax/src/bracket.rs for set theory
    // (where Φ is disabled), written in the point-free I/K/B/C/S vocabulary:
    //
    //   Empty = λe. ∀x. (x ∈ e → False)
    //         = (∀ ((C ((→ B) (∈ C) B) B) False C) B)
    //   Ext   = λa. λb. ∀x. (x ∈ a = x ∈ b)
    //         = ((∀ B) ((B (S ((= B) (∈ C) B) B) B) (∈ C) C) B)
    //   Pair  = λa. λb. λp. ∀x. (x ∈ p = (x = a ∨ x = b))
    //         = (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B)
    //            ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B)
    //
    // They are rebuilt from the kernel's own constants and hash-consed by the
    // arena, so repeated calls yield identical `TermId`s and agree with the
    // terms an untrusted script produces for the natural λ abbreviations.

    /// The fixed `Empty` predicate `λe. ∀x. x ∈ e → False`.
    fn set_empty_template(&mut self) -> TermId {
        let c = self.consts;
        let b_imp = self.app1(c.comb_b, c.imp);
        let c_mem = self.app1(c.comb_c, c.mem);
        let b_b_imp_c_mem = self.app2(c.comb_b, b_imp, c_mem);
        let b_c_prev = self.app2(c.comb_b, c.comb_c, b_b_imp_c_mem);
        let c_prev_false = self.app2(c.comb_c, b_c_prev, c.falsity);
        self.app2(c.comb_b, c.forall, c_prev_false)
    }

    /// The fixed `Succ` predicate
    /// `λx. λs. ∀t. (t ∈ s = (t ∈ x ∨ t = x))`.
    fn set_succ_template(&mut self) -> TermId {
        let c = self.consts();
        let t0 = self.app(c.comb_b, &[c.forall]);
        let t1 = self.app(c.comb_b, &[c.eq]);
        let t2 = self.app(c.comb_c, &[c.mem]);
        let t3 = self.app(c.comb_b, &[t1, t2]);
        let t4 = self.app(c.comb_b, &[c.comb_s, t3]);
        let t5 = self.app(c.comb_c, &[t4]);
        let t6 = self.app(c.comb_b, &[c.or]);
        let t7 = self.app(c.comb_b, &[t6, t2]);
        let t8 = self.app(c.comb_b, &[c.comb_s, t7]);
        let t9 = self.app(c.comb_c, &[c.eq]);
        let t10 = self.app(c.comb_s, &[t8, t9]);
        let t11 = self.app(c.comb_b, &[t5, t10]);
        self.app(c.comb_b, &[t0, t11])
    }

    /// The fixed `UnionPred` predicate
    /// `λa. λu. ∀x. (x ∈ u = ∃y. (y ∈ a ∧ x ∈ y))`.
    fn set_union_pred_template(&mut self) -> TermId {
        let c = self.consts();
        let t0 = self.app(c.comb_b, &[c.forall]);
        let t1 = self.app(c.comb_b, &[c.eq]);
        let t2 = self.app(c.comb_c, &[c.mem]);
        let t3 = self.app(c.comb_b, &[t1, t2]);
        let t4 = self.app(c.comb_b, &[c.comb_s, t3]);
        let t5 = self.app(c.comb_c, &[t4]);
        let t6 = self.app(c.comb_b, &[c.exists]);
        let t7 = self.app(c.comb_b, &[c.and]);
        let t8 = self.app(c.comb_b, &[t7, t2]);
        let t9 = self.app(c.comb_b, &[c.comb_s, t8]);
        let t10 = self.app(c.comb_b, &[c.comb_b, t9]);
        let t11 = self.app(c.comb_c, &[t10, c.mem]);
        let t12 = self.app(c.comb_b, &[t6, t11]);
        let t13 = self.app(c.comb_b, &[t5, t12]);
        self.app(c.comb_b, &[t0, t13])
    }

    /// The fixed `PowerPred` predicate
    /// `λa. λp. ∀x. (x ∈ p = ∀t. (t ∈ x → t ∈ a))`.
    fn set_power_pred_template(&mut self) -> TermId {
        let c = self.consts();
        let t0 = self.app(c.comb_b, &[c.forall]);
        let t1 = self.app(c.comb_b, &[c.eq]);
        let t2 = self.app(c.comb_c, &[c.mem]);
        let t3 = self.app(c.comb_b, &[t1, t2]);
        let t4 = self.app(c.comb_b, &[c.comb_s, t3]);
        let t5 = self.app(c.comb_c, &[t4]);
        let t6 = self.app(c.comb_b, &[c.imp]);
        let t7 = self.app(c.comb_b, &[t6, t2]);
        let t8 = self.app(c.comb_b, &[c.comb_s, t7]);
        let t9 = self.app(c.comb_c, &[t8]);
        let t10 = self.app(c.comb_b, &[t9, t2]);
        let t11 = self.app(c.comb_b, &[t0, t10]);
        let t12 = self.app(c.comb_b, &[t5, t11]);
        self.app(c.comb_b, &[t0, t12])
    }

    /// The fixed `Ind` predicate
    /// `λi. (∃e. (e ∈ i ∧ Empty(e)) ∧
    ///       ∀x. (x ∈ i → ∃s. (s ∈ i ∧ Succ(x,s))))`,
    /// where `Empty` and `Succ` are the closed templates above.
    fn set_ind_template(&mut self) -> TermId {
        let c = self.consts();
        let empty = self.set_empty_template();
        let succ = self.set_succ_template();
        let t0 = self.app(c.comb_b, &[c.and, empty]);
        let t1 = self.app(c.comb_s, &[t0]);
        let t2 = self.app(c.comb_c, &[c.mem]);
        let t3 = self.app(c.comb_b, &[t1, t2]);
        let t4 = self.app(c.comb_b, &[c.exists, t3]);
        let t5 = self.app(c.comb_b, &[c.and, t4]);
        let t6 = self.app(c.comb_b, &[c.imp]);
        let t7 = self.app(c.comb_b, &[t6, t2]);
        let t8 = self.app(c.comb_b, &[c.comb_s, t7]);
        let t9 = self.app(c.comb_b, &[c.exists]);
        let t10 = self.app(c.comb_b, &[c.and]);
        let t11 = self.app(c.comb_b, &[t10, t2]);
        let t12 = self.app(c.comb_b, &[c.comb_s, t11]);
        let t13 = self.app(c.comb_b, &[c.comb_b, t12]);
        let t14 = self.app(c.comb_c, &[t13, succ]);
        let t15 = self.app(c.comb_b, &[t9, t14]);
        let t16 = self.app(c.comb_s, &[t8, t15]);
        let t17 = self.app(c.comb_b, &[c.forall, t16]);
        self.app(c.comb_s, &[t5, t17])
    }

    /// The fixed `NonEmpty` predicate `λa. ∃x. x ∈ a`.
    fn set_nonempty_template(&mut self) -> TermId {
        let c = self.consts();
        let t0 = self.app(c.comb_c, &[c.mem]);
        self.app(c.comb_b, &[c.exists, t0])
    }

    /// The fixed `Regular` predicate
    /// `λa. ∃x. (x ∈ a ∧ ¬∃y. (y ∈ x ∧ y ∈ a))`.
    fn set_regular_template(&mut self) -> TermId {
        let c = self.consts();
        let t0 = self.app(c.comb_b, &[c.and]);
        let t1 = self.app(c.comb_c, &[c.mem]);
        let t2 = self.app(c.comb_b, &[t0, t1]);
        let t3 = self.app(c.comb_b, &[c.comb_s, t2]);
        let t4 = self.app(c.comb_b, &[c.imp]);
        let t5 = self.app(c.comb_b, &[c.exists]);
        let t6 = self.app(c.comb_c, &[t3]);
        let t7 = self.app(c.comb_b, &[t6, t1]);
        let t8 = self.app(c.comb_b, &[t5, t7]);
        let t9 = self.app(c.comb_b, &[t4, t8]);
        let t10 = self.app(c.comb_b, &[c.comb_c, t9]);
        let t11 = self.app(c.comb_c, &[t10, c.falsity]);
        let t12 = self.app(c.comb_s, &[t3, t11]);
        self.app(c.comb_b, &[c.exists, t12])
    }

    /// The fixed `Ext` predicate `λa. λb. ∀x. (x ∈ a = x ∈ b)`.
    fn set_ext_template(&mut self) -> TermId {
        let c = self.consts;
        let b_forall = self.app1(c.comb_b, c.forall);
        let b_eq = self.app1(c.comb_b, c.eq);
        let c_mem = self.app1(c.comb_c, c.mem);
        let b_b_eq_c_mem = self.app2(c.comb_b, b_eq, c_mem);
        let b_s_prev = self.app2(c.comb_b, c.comb_s, b_b_eq_c_mem);
        let b_b_prev = self.app2(c.comb_b, c.comb_b, b_s_prev);
        let c_mem_2 = self.app1(c.comb_c, c.mem);
        let c_prev_c_mem = self.app2(c.comb_c, b_b_prev, c_mem_2);
        self.app2(c.comb_b, b_forall, c_prev_c_mem)
    }

    /// The fixed `Pair` predicate
    /// `λa. λb. λp. ∀x. (x ∈ p = (x = a ∨ x = b))`.
    fn set_pair_template(&mut self) -> TermId {
        let c = self.consts;
        let b_forall = self.app1(c.comb_b, c.forall);
        let b_b_forall = self.app1(c.comb_b, b_forall);
        let b_eq = self.app1(c.comb_b, c.eq);
        let c_mem = self.app1(c.comb_c, c.mem);
        let b_b_eq_c_mem = self.app2(c.comb_b, b_eq, c_mem);
        let b_s_eq_mem = self.app2(c.comb_b, c.comb_s, b_b_eq_c_mem);
        let c_b_s_eq_mem = self.app1(c.comb_c, b_s_eq_mem);
        let b_c_prev = self.app1(c.comb_b, c_b_s_eq_mem);
        let b_or = self.app1(c.comb_b, c.or);
        let c_eq = self.app1(c.comb_c, c.eq);
        let b_b_or_c_eq = self.app2(c.comb_b, b_or, c_eq);
        let b_s_or_eq = self.app2(c.comb_b, c.comb_s, b_b_or_c_eq);
        let b_b_s_or_eq = self.app2(c.comb_b, c.comb_b, b_s_or_eq);
        let c_eq_2 = self.app1(c.comb_c, c.eq);
        let c_prev_c_eq = self.app2(c.comb_c, b_b_s_or_eq, c_eq_2);
        let b_pref_tail = self.app2(c.comb_b, b_c_prev, c_prev_c_eq);
        self.app2(c.comb_b, b_b_forall, b_pref_tail)
    }

    /// The fixed separation template
    /// `λa. λP. λb. ∀x. (x ∈ b = (x ∈ a ∧ P x))`.
    fn set_sep_template(&mut self) -> TermId {
        let c = self.consts;
        let t0 = self.app(c.comb_b, &[c.forall]);
        let t1 = self.app(c.comb_b, &[t0]);
        let t2 = self.app(c.comb_b, &[c.eq]);
        let t3 = self.app(c.comb_c, &[c.mem]);
        let t4 = self.app2(c.comb_b, t2, t3);
        let t5 = self.app2(c.comb_b, c.comb_s, t4);
        let t6 = self.app(c.comb_c, &[t5]);
        let t7 = self.app(c.comb_b, &[t6]);
        let t8 = self.app(c.comb_b, &[c.and]);
        let t9 = self.app2(c.comb_b, t8, t3);
        let t10 = self.app2(c.comb_b, c.comb_s, t9);
        let t11 = self.app2(c.comb_b, c.comb_b, t10);
        let t12 = self.app2(c.comb_c, c.comb_b, c.comb_i);
        let t13 = self.app2(c.comb_c, t11, t12);
        let t14 = self.app2(c.comb_b, t7, t13);
        self.app2(c.comb_b, t1, t14)
    }

    /// The fixed replacement premise template
    /// `λa. λR. ∀x. (x ∈ a → ∃y. (R x y ∧ ∀z. (R x z → z = y)))`.
    fn set_repl_prem_template(&mut self) -> TermId {
        let c = self.consts;
        let t0 = self.app(c.comb_b, &[c.forall]);
        let t1 = self.app(c.comb_b, &[c.imp]);
        let t2 = self.app(c.comb_c, &[c.mem]);
        let t3 = self.app2(c.comb_b, t1, t2);
        let t4 = self.app2(c.comb_b, c.comb_s, t3);
        let t5 = self.app2(c.comb_b, c.comb_b, t4);
        let t6 = self.app(c.comb_b, &[c.exists]);
        let t7 = self.app(c.comb_b, &[c.comb_s]);
        let t8 = self.app(c.comb_b, &[c.and]);
        let t9 = self.app(c.comb_b, &[t8]);
        let t10 = self.app(c.comb_b, &[c.comb_b]);
        let t11 = self.app2(c.comb_c, c.comb_b, c.comb_i);
        let t12 = self.app2(c.comb_b, t10, t11);
        let t13 = self.app2(c.comb_b, c.comb_c, t12);
        let t14 = self.app2(c.comb_c, t13, c.comb_i);
        let t15 = self.app2(c.comb_b, t9, t14);
        let t16 = self.app2(c.comb_b, t7, t15);
        let t17 = self.app2(c.comb_b, c.comb_s, t16);
        let t18 = self.app(c.comb_b, &[t0]);
        let t19 = self.app(c.comb_b, &[t1]);
        let t20 = self.app2(c.comb_b, t19, t14);
        let t21 = self.app2(c.comb_b, t7, t20);
        let t22 = self.app2(c.comb_b, t10, t21);
        let t23 = self.app2(c.comb_b, c.comb_c, t22);
        let t24 = self.app(c.comb_c, &[c.eq]);
        let t25 = self.app2(c.comb_c, t23, t24);
        let t26 = self.app2(c.comb_b, t18, t25);
        let t27 = self.app2(c.comb_s, t17, t26);
        let t28 = self.app2(c.comb_b, t6, t27);
        let t29 = self.app2(c.comb_c, t5, t28);
        self.app2(c.comb_b, t0, t29)
    }

    /// The fixed replacement image template
    /// `λa. λR. ∃b. ∀y. (y ∈ b = ∃x. (x ∈ a ∧ R x y))`.
    fn set_repl_img_template(&mut self) -> TermId {
        let c = self.consts;
        let t0 = self.app(c.comb_b, &[c.exists]);
        let t1 = self.app(c.comb_b, &[c.forall]);
        let t2 = self.app(c.comb_b, &[t1]);
        let t3 = self.app(c.comb_b, &[c.eq]);
        let t4 = self.app(c.comb_c, &[c.mem]);
        let t5 = self.app2(c.comb_b, t3, t4);
        let t6 = self.app2(c.comb_b, c.comb_s, t5);
        let t7 = self.app(c.comb_c, &[t6]);
        let t8 = self.app(c.comb_b, &[t7]);
        let t9 = self.app(c.comb_b, &[t0]);
        let t10 = self.app(c.comb_b, &[c.and]);
        let t11 = self.app2(c.comb_b, t10, t4);
        let t12 = self.app2(c.comb_b, c.comb_s, t11);
        let t13 = self.app2(c.comb_b, c.comb_b, t12);
        let t14 = self.app2(c.comb_b, c.comb_b, t13);
        let t15 = self.app2(c.comb_c, c.comb_b, c.comb_i);
        let t16 = self.app2(c.comb_b, c.comb_c, t15);
        let t17 = self.app2(c.comb_c, t14, t16);
        let t18 = self.app2(c.comb_b, t9, t17);
        let t19 = self.app2(c.comb_b, t8, t18);
        let t20 = self.app2(c.comb_b, t2, t19);
        self.app2(c.comb_b, t0, t20)
    }

    /// The fixed choice-axiom templates `Prem` and `Sel`:
    ///
    /// ```text
    /// NonEmpty = λf. ∀a. (a ∈ f → ∃x. x ∈ a)
    /// DisjPair = λa. λb. (a = b ∨ (∃x. (x ∈ a ∧ x ∈ b)) → False)
    /// Disjoint = λf. ∀a. (a ∈ f → ∀b. (b ∈ f → DisjPair a b))
    /// Prem     = λf. NonEmpty f ∧ Disjoint f
    /// Sel      = λf. λc. ∀a. (a ∈ f → ∃x. (x ∈ a ∧ x ∈ c ∧
    ///                                  ∀y. ((y ∈ a ∧ y ∈ c) → y = x)))
    /// ```
    ///
    /// All five templates are hardcoded I/K/B/C/S-only combinator trees; the
    /// shared subtrees are built once and hash-consed by the arena.  Returns
    /// `(Prem, Sel)`.
    fn choice_axiom_templates(&mut self) -> (TermId, TermId) {
        let c = self.consts();
        let t0 = self.app(c.comb_b, &[c.imp]);
        let t1 = self.app(c.comb_c, &[c.mem]);
        let t2 = self.app(c.comb_b, &[t0, t1]);
        let t3 = self.app(c.comb_b, &[c.comb_s, t2]);
        let t4 = self.app(c.comb_b, &[c.exists, t1]);
        let t5 = self.app(c.comb_c, &[t3, t4]);
        let t6 = self.app(c.comb_b, &[c.forall, t5]);
        let t7 = self.app(c.comb_b, &[c.or]);
        let t8 = self.app(c.comb_b, &[t7, c.eq]);
        let t9 = self.app(c.comb_b, &[c.comb_s, t8]);
        let t10 = self.app(c.comb_b, &[c.exists]);
        let t11 = self.app(c.comb_b, &[c.and]);
        let t12 = self.app(c.comb_b, &[t11, t1]);
        let t13 = self.app(c.comb_b, &[c.comb_s, t12]);
        let t14 = self.app(c.comb_b, &[c.comb_b, t13]);
        let t15 = self.app(c.comb_c, &[t14, t1]);
        let t16 = self.app(c.comb_b, &[t10, t15]);
        let t17 = self.app(c.comb_b, &[t0, t16]);
        let t18 = self.app(c.comb_b, &[c.comb_c, t17]);
        let t19 = self.app(c.comb_c, &[t18, c.falsity]);
        let t20 = self.app(c.comb_s, &[t9, t19]);
        let t21 = self.app(c.comb_b, &[c.forall]);
        let t22 = self.app(c.comb_b, &[c.comb_b, t3]);
        let t23 = self.app(c.comb_c, &[t22, t20]);
        let t24 = self.app(c.comb_b, &[t21, t23]);
        let t25 = self.app(c.comb_s, &[t3, t24]);
        let t26 = self.app(c.comb_b, &[c.forall, t25]);
        let t27 = self.app(c.comb_b, &[c.and, t6]);
        let t28 = self.app(c.comb_s, &[t27, t26]);
        let t29 = self.app(c.comb_b, &[c.comb_s]);
        let t30 = self.app(c.comb_b, &[t11]);
        let t31 = self.app(c.comb_c, &[t13]);
        let t32 = self.app(c.comb_b, &[t31, t1]);
        let t33 = self.app(c.comb_b, &[t30, t32]);
        let t34 = self.app(c.comb_b, &[t29, t33]);
        let t35 = self.app(c.comb_b, &[c.comb_s, t34]);
        let t36 = self.app(c.comb_b, &[t21]);
        let t37 = self.app(c.comb_b, &[c.comb_b]);
        let t38 = self.app(c.comb_b, &[t0]);
        let t39 = self.app(c.comb_b, &[t38, t32]);
        let t40 = self.app(c.comb_b, &[t29, t39]);
        let t41 = self.app(c.comb_b, &[t37, t40]);
        let t42 = self.app(c.comb_b, &[c.comb_c, t41]);
        let t43 = self.app(c.comb_c, &[c.eq]);
        let t44 = self.app(c.comb_c, &[t42, t43]);
        let t45 = self.app(c.comb_b, &[t36, t44]);
        let t46 = self.app(c.comb_s, &[t35, t45]);
        let t47 = self.app(c.comb_b, &[t10, t46]);
        let t48 = self.app(c.comb_c, &[t22, t47]);
        let t49 = self.app(c.comb_b, &[t21, t48]);
        (t28, t49)
    }

    /// Checks that `term` has the given sort, reporting a mismatch as
    /// [`ErrorKind::IllSorted`].
    fn check_mode_sort(&mut self, term: TermId, expected: Ty, what: &str) -> Result<(), Error> {
        let inferred = self.infer(term);
        let ty = match inferred {
            Ok(ty) => ty,
            Err(err) => {
                return Err(Error::new(
                    ErrorKind::IllSorted,
                    format!(
                        "{what} `{}` is ill-sorted: {}",
                        self.arena.rpn(term),
                        err.message
                    ),
                ))
            }
        };
        match self.sort.unify(&ty, &expected) {
            Ok(()) => Ok(()),
            Err(err) => Err(Error::new(
                ErrorKind::IllSorted,
                format!(
                    "{what} `{}` has the wrong sort: {}",
                    self.arena.rpn(term),
                    err.message
                ),
            )),
        }
    }

    /// Raw-signature pre-scan: every non-built-in atom reachable from the
    /// original arguments must already resolve to exactly `Set`, even when it
    /// occurs only inside an erased `K` argument.  Returns the verified
    /// external set parameters by identity.
    fn collect_mode_set_atoms(
        &mut self,
        terms: &[TermId],
        budget: &mut ModeBudget,
    ) -> Result<HashSet<AtomId>, Error> {
        let mut stack: Vec<TermId> = terms.to_vec();
        let mut visited_terms: HashSet<TermId> = HashSet::new();
        let mut seen_atoms: HashSet<AtomId> = HashSet::new();
        let mut set_atoms: HashSet<AtomId> = HashSet::new();

        while let Some(term) = stack.pop() {
            if !visited_terms.insert(term) {
                continue;
            }
            budget.spend_node()?;
            if let Some((head, args)) = self.arena.as_app(term) {
                stack.extend_from_slice(args);
                self.check_mode_atom(head, &mut seen_atoms, &mut set_atoms)?;
            } else if let Some(atom) = self.arena.as_atom(term) {
                self.check_mode_atom(atom, &mut seen_atoms, &mut set_atoms)?;
            } else {
                return Err(Error::new(
                    ErrorKind::NotFirstOrder,
                    "internal error: term is neither an atom nor an application",
                ));
            }
        }
        Ok(set_atoms)
    }

    fn check_mode_atom(
        &mut self,
        atom: AtomId,
        seen: &mut HashSet<AtomId>,
        set_atoms: &mut HashSet<AtomId>,
    ) -> Result<(), Error> {
        if !seen.insert(atom) || self.is_builtin(atom) {
            return Ok(());
        }
        let term = self.arena.app_atom(atom, &[]);
        let inferred = self.infer(term);
        let ty = match inferred {
            Ok(ty) => ty,
            Err(err) => return Err(self.ill_sorted(term, err)),
        };
        let resolved = self.sort.resolve(&ty);
        if resolved != Ty::Set {
            return Err(Error::new(
                ErrorKind::NotFirstOrder,
                format!(
                    "free parameter `{}` in a separation/replacement predicate must resolve to sort Set, found {}",
                    self.arena.atom_name(atom),
                    self.sort.diagnostic(&resolved, &mut Vec::new())
                ),
            ));
        }
        set_atoms.insert(atom);
        Ok(())
    }

    /// Runs a mode-gated set axiom body inside one committed-on-success sort
    /// transaction.  GVN is consulted only after the whole validation/mode
    /// check transaction has succeeded, so a failed call can never return a
    /// cached theorem.
    fn make_mode_checked(
        &mut self,
        prop: TermId,
        validate: impl FnOnce(&mut Self) -> Result<(), Error>,
    ) -> Result<Thm, Error> {
        let result = self.sort_transaction_error(|kernel| {
            validate(kernel)?;
            match kernel.check_prop_sort(prop) {
                Ok(()) => Ok(()),
                Err(err) => Err(kernel.ill_sorted(prop, err)),
            }
        });
        result?;
        if let Some(thm) = self.gvn_lookup(prop, 0) {
            return Ok(thm);
        }
        let thm = Thm {
            kernel: self.id,
            prop,
            hyps: 0,
        };
        self.gvn_insert(prop, 0, thm);
        Ok(thm)
    }

    fn eq_parts(&self, prop: TermId) -> Result<(TermId, TermId), Error> {
        match self.arena.as_app(prop) {
            Some((head, args)) if head == self.consts.eq_head && args.len() == 2 => {
                Ok((args[0], args[1]))
            }
            _ => Err(Error::new(
                ErrorKind::NotEquality,
                format!(
                    "expected an equation `(= lhs rhs)`, got {}",
                    self.arena.rpn(prop)
                ),
            )),
        }
    }

    fn render_path(path: &[u32]) -> String {
        if path.is_empty() {
            "<root>".to_owned()
        } else {
            path.iter()
                .map(u32::to_string)
                .collect::<Vec<_>>()
                .join(".")
        }
    }

    fn is_builtin(&self, atom: AtomId) -> bool {
        self.builtin_atoms.contains(&atom)
            && !(self.theory == Theory::Pa && atom == self.consts.mem_head)
    }

    /// The individual domain of the current theory: `Nat` in PA and `Set` in
    /// ZF/ZFC.
    fn domain_sort(&self) -> Ty {
        match self.theory {
            Theory::Pa => Ty::Nat,
            Theory::Zf | Theory::Zfc => Ty::Set,
        }
    }

    /// Reconstructs the intended sort of an atom occurrence.
    ///
    /// Built-ins receive their declared signature (fresh variables for
    /// polymorphic constants); every other atom is a parameter and keeps one
    /// persistent sort variable per kernel.  A built-in that the current theory
    /// disables is rejected here with a clear `SortError`; it is never allowed
    /// to fall through into the parameter branch.
    fn atom_type(&mut self, atom: AtomId) -> Result<Ty, SortError> {
        if !self.is_builtin(atom) {
            if let Some(stored) = self.param_sorts.get(&atom) {
                return Ok(self.sort.resolve(stored));
            }
            let var = self.sort.fresh();
            self.param_sorts.insert(atom, var.clone());
            self.param_trail.push(atom);
            return Ok(var);
        }

        // Order matches the construction of `builtin_atoms` in `new`.
        let [falsity, zero, succ, plus, eq, imp, forall, natp, i, k, b, c, s, phi, exists, le, lt, sub, or, mul, and, mem] =
            self.builtin_atoms;

        if self.theory != Theory::Pa
            && (atom == zero
                || atom == succ
                || atom == plus
                || atom == mul
                || atom == natp
                || atom == le
                || atom == lt
                || atom == sub
                || atom == phi)
        {
            return Err(SortError::new(format!(
                "constant `{}` is not available in theory {}",
                self.arena.atom_name(atom),
                self.theory
            )));
        }

        if atom == falsity {
            Ok(Ty::Prop)
        } else if atom == zero {
            Ok(Ty::Nat)
        } else if atom == succ {
            Ok(Ty::arrow(Ty::Nat, Ty::Nat))
        } else if atom == plus {
            Ok(Ty::arrow(Ty::Nat, Ty::arrow(Ty::Nat, Ty::Nat)))
        } else if atom == natp {
            Ok(Ty::arrow(Ty::Nat, Ty::Prop))
        } else if atom == eq {
            let a = self.sort.fresh();
            Ok(Ty::arrow(a.clone(), Ty::arrow(a, Ty::Prop)))
        } else if atom == imp {
            Ok(Ty::arrow(Ty::Prop, Ty::arrow(Ty::Prop, Ty::Prop)))
        } else if atom == forall || atom == exists {
            let domain = self.domain_sort();
            Ok(Ty::arrow(Ty::arrow(domain, Ty::Prop), Ty::Prop))
        } else if atom == le || atom == lt {
            Ok(Ty::arrow(Ty::Nat, Ty::arrow(Ty::Nat, Ty::Prop)))
        } else if atom == sub {
            Ok(Ty::arrow(Ty::Nat, Ty::arrow(Ty::Nat, Ty::Nat)))
        } else if atom == or || atom == and {
            Ok(Ty::arrow(Ty::Prop, Ty::arrow(Ty::Prop, Ty::Prop)))
        } else if atom == mul {
            Ok(Ty::arrow(Ty::Nat, Ty::arrow(Ty::Nat, Ty::Nat)))
        } else if atom == i {
            let a = self.sort.fresh();
            Ok(Ty::arrow(a.clone(), a))
        } else if atom == k {
            let a = self.sort.fresh();
            let b_ty = self.sort.fresh();
            Ok(Ty::arrow(a.clone(), Ty::arrow(b_ty, a)))
        } else if atom == b {
            let a = self.sort.fresh();
            let b_ty = self.sort.fresh();
            let c_ty = self.sort.fresh();
            Ok(Ty::arrow(
                Ty::arrow(b_ty.clone(), c_ty.clone()),
                Ty::arrow(Ty::arrow(a.clone(), b_ty), Ty::arrow(a, c_ty)),
            ))
        } else if atom == c {
            let a = self.sort.fresh();
            let b_ty = self.sort.fresh();
            let c_ty = self.sort.fresh();
            Ok(Ty::arrow(
                Ty::arrow(a.clone(), Ty::arrow(b_ty.clone(), c_ty.clone())),
                Ty::arrow(b_ty, Ty::arrow(a, c_ty)),
            ))
        } else if atom == s {
            let a = self.sort.fresh();
            let b_ty = self.sort.fresh();
            let c_ty = self.sort.fresh();
            Ok(Ty::arrow(
                Ty::arrow(a.clone(), Ty::arrow(b_ty.clone(), c_ty.clone())),
                Ty::arrow(Ty::arrow(a.clone(), b_ty), Ty::arrow(a, c_ty)),
            ))
        } else if atom == phi {
            let a = self.sort.fresh();
            let b_ty = self.sort.fresh();
            Ok(Ty::arrow(
                Ty::arrow(a.clone(), Ty::arrow(b_ty.clone(), Ty::Prop)),
                Ty::arrow(
                    Ty::arrow(Ty::Nat, a),
                    Ty::arrow(Ty::arrow(Ty::Nat, b_ty), Ty::arrow(Ty::Nat, Ty::Prop)),
                ),
            ))
        } else if atom == mem {
            Ok(Ty::arrow(Ty::Set, Ty::arrow(Ty::Set, Ty::Prop)))
        } else {
            Err(SortError::new(format!(
                "internal error: unhandled built-in `{}`",
                self.arena.atom_name(atom)
            )))
        }
    }

    /// Infers the sort of a term.
    fn infer(&mut self, term: TermId) -> Result<Ty, SortError> {
        if self.infer_depth == 0 {
            self.infer_memo.clear();
        }
        self.infer_depth += 1;
        let result = self.infer_inner(term);
        self.infer_depth -= 1;
        result
    }

    fn infer_inner(&mut self, term: TermId) -> Result<Ty, SortError> {
        if let Some(ty) = self.gvn_cached_sort(term) {
            return Ok(ty);
        }
        if self.gvn.is_none() {
            if let Some(ty) = self.infer_memo.get(&term) {
                return Ok(ty.clone());
            }
        }
        let ty = self.infer_uncached(term)?;
        // Only ground sorts are values: a sort that still mentions a
        // unification variable can change when that variable is bound later.
        if self.sort_has_no_var(&ty) {
            if self.gvn.is_some() {
                self.gvn_cache_sort(term, &self.sort.resolve(&ty));
            } else {
                let resolved = self.sort.resolve(&ty);
                self.infer_memo.insert(term, resolved);
            }
        }
        Ok(ty)
    }

    /// Whether `ty` mentions no unification variable.
    fn sort_has_no_var(&self, ty: &Ty) -> bool {
        match self.sort.resolve_ref(ty) {
            Ty::Var(_) => false,
            Ty::Arrow(pair) => self.sort_has_no_var(&pair.0) && self.sort_has_no_var(&pair.1),
            Ty::Nat | Ty::Set | Ty::Prop => true,
        }
    }

    /// A memoized ground sort for `term` (GVN only).
    fn gvn_cached_sort(&mut self, term: TermId) -> Option<Ty> {
        self.gvn.as_mut().and_then(|gvn| gvn.cached_sort(term))
    }

    /// Memoizes a ground sort for `term` (GVN only).
    fn gvn_cache_sort(&mut self, term: TermId, ty: &Ty) {
        if let Some(gvn) = self.gvn.as_mut() {
            gvn.cache_sort(term, ty);
            self.sort_cache_trail.push(term);
        }
    }

    fn infer_uncached(&mut self, term: TermId) -> Result<Ty, SortError> {
        let Some((head, args)) = self.arena.as_app(term) else {
            let atom = self.arena.as_atom(term).ok_or_else(|| SortError {
                message: "internal error: term is neither atom nor application".to_owned(),
            })?;
            return self.atom_type(atom);
        };

        let arity = args.len();
        let mut ty = self.atom_type(head)?;
        for i in 0..arity {
            let arg = self.arena.as_app(term).unwrap().1[i];
            let arg_ty = self.infer(arg)?;
            // Unifying (A -> B) with (arg -> fresh) needs only A = arg:
            // the fresh result occurs nowhere else and can be replaced by B.
            ty = if let Ty::Arrow(pair) = &ty {
                self.sort.unify(&pair.0, &arg_ty)?;
                pair.1.clone()
            } else {
                let rest = self.sort.fresh();
                self.sort.unify(&ty, &Ty::arrow(arg_ty, rest.clone()))?;
                rest
            };
        }
        Ok(ty)
    }

    fn check_sorted_prop(&mut self, prop: TermId) -> Result<(), SortError> {
        if self.gvn_gate_passed(prop) {
            return Ok(());
        }
        self.check_sorted_prop_uncached(prop)
    }

    fn check_sorted_prop_uncached(&mut self, prop: TermId) -> Result<(), SortError> {
        // A rejected theorem must not leave partial sort bindings behind.  The
        // checker unifies while it walks, so a failure halfway through could
        // otherwise pin a parameter (or refine an existing variable) and make a
        // later, unrelated check fail.  The transaction below journals only the
        // bindings this check writes, so the cost is linear in one proposition
        // instead of a copy of the whole substitution table.
        self.sort_transaction(|kernel| kernel.check_prop_sort(prop))
    }

    /// Infers `prop` and unifies its sort with `Prop`, inside the caller's
    /// sort transaction when one is already open.
    fn check_prop_sort(&mut self, prop: TermId) -> Result<(), SortError> {
        match self.infer(prop) {
            Ok(ty) => self.sort.unify(&ty, &Ty::Prop),
            Err(err) => Err(err),
        }
    }

    /// Runs `body` inside a committed-on-success sort transaction.
    fn sort_transaction<T>(
        &mut self,
        body: impl FnOnce(&mut Self) -> Result<T, SortError>,
    ) -> Result<T, SortError> {
        let mark = self.sort.mark();
        let parameters = self.param_trail.len();
        let cached = self.sort_cache_trail.len();
        self.sort_depth += 1;
        match body(self) {
            Ok(value) => {
                self.sort_depth -= 1;
                if self.sort_depth == 0 {
                    self.sort.commit(mark);
                    self.param_trail.clear();
                    self.sort_cache_trail.clear();
                }
                Ok(value)
            }
            Err(err) => {
                self.sort_depth -= 1;
                self.rollback_sorts(mark, parameters, cached);
                Err(err)
            }
        }
    }

    /// Like [`Kernel::sort_transaction`], but preserving the caller's
    /// [`Error`] kind while rolling back every sort binding and parameter pin
    /// on failure.
    fn sort_transaction_error<T>(
        &mut self,
        body: impl FnOnce(&mut Self) -> Result<T, Error>,
    ) -> Result<T, Error> {
        let mark = self.sort.mark();
        let parameters = self.param_trail.len();
        let cached = self.sort_cache_trail.len();
        self.sort_depth += 1;
        match body(self) {
            Ok(value) => {
                self.sort_depth -= 1;
                if self.sort_depth == 0 {
                    self.sort.commit(mark);
                    self.param_trail.clear();
                    self.sort_cache_trail.clear();
                }
                Ok(value)
            }
            Err(err) => {
                self.sort_depth -= 1;
                self.rollback_sorts(mark, parameters, cached);
                Err(err)
            }
        }
    }

    /// Runs `body` inside a sort transaction that is *always* rolled back.
    ///
    /// Used for read-only sort queries: asking whether a term is a function must
    /// never pin a parameter's sort.
    fn sort_probe<T>(&mut self, body: impl FnOnce(&mut Self) -> T) -> T {
        let mark = self.sort.mark();
        let parameters = self.param_trail.len();
        let cached = self.sort_cache_trail.len();
        self.sort_depth += 1;
        let value = body(self);
        self.sort_depth -= 1;
        self.rollback_sorts(mark, parameters, cached);
        value
    }

    /// Undoes every sort binding and parameter sort created since the mark.
    fn rollback_sorts(&mut self, mark: crate::sort::SortMark, parameters: usize, cached: usize) {
        while self.sort_cache_trail.len() > cached {
            let term = self
                .sort_cache_trail
                .pop()
                .expect("cache trail length checked");
            if let Some(gvn) = self.gvn.as_mut() {
                gvn.forget_sort(term);
            }
        }
        self.sort.rollback(mark);
        while self.param_trail.len() > parameters {
            let atom = self
                .param_trail
                .pop()
                .expect("parameter trail length checked");
            self.param_sorts.remove(&atom);
        }
        if self.sort_depth == 0 {
            self.param_trail.clear();
        }
    }

    /// Returns whether `atom` occurs anywhere in `term`.
    fn occurs_in(&mut self, term: TermId, atom: AtomId) -> bool {
        self.search.occurs(&self.arena, &[term], atom)
    }

    /// The shared eigenparameter condition of the quantifier rules.
    ///
    /// `term` is the part of the conclusion that must not depend on the
    /// generalized/witnessed parameter.  `forall_intro` and `ex_elim` both call
    /// this helper (and [`Kernel::ensure_absent_from_hyps`]), so the rules
    /// cannot drift apart.
    fn ensure_absent_from_term(
        &mut self,
        rule: &str,
        atom: AtomId,
        term: TermId,
        term_label: &str,
    ) -> Result<(), Error> {
        if self.occurs_in(term, atom) {
            return Err(Error::new(
                ErrorKind::NotFresh,
                format!(
                    "{rule}: the eigenparameter `{}` occurs in {term_label} {}",
                    self.arena.atom_name(atom),
                    self.arena.rpn(term)
                ),
            ));
        }
        Ok(())
    }

    /// The open-derivation half of the eigenparameter condition.
    fn ensure_absent_from_hyps(
        &mut self,
        rule: &str,
        atom: AtomId,
        hyps: HypSetId,
    ) -> Result<(), Error> {
        if self.occurs_in_hyps(hyps, atom) {
            let hypotheses = self
                .hyps(hyps)
                .iter()
                .map(|hyp| self.arena.rpn(*hyp))
                .collect::<Vec<_>>()
                .join(", ");
            return Err(Error::new(
                ErrorKind::NotFresh,
                format!(
                    "{rule}: the eigenparameter `{}` occurs in an undischarged hypothesis\n  hypotheses: {hypotheses}",
                    self.arena.atom_name(atom)
                ),
            ));
        }
        Ok(())
    }

    // ------------------------------------------------------------------
    // inference rules
    // ------------------------------------------------------------------

    /// Modus ponens: from `⊢ P` and `⊢ P → Q`, conclude `⊢ Q`.
    pub fn mp(&mut self, antecedent: &Thm, implication: &Thm) -> Result<Thm, Error> {
        self.check(antecedent)?;
        self.check(implication)?;

        let Some((head, args)) = self.arena.as_app(implication.prop) else {
            return Err(Error::new(
                ErrorKind::NotImplication,
                format!(
                    "modus ponens: expected an implication, got {}",
                    self.arena.rpn(implication.prop)
                ),
            ));
        };

        if head != self.consts.imp_head || args.len() != 2 {
            return Err(Error::new(
                ErrorKind::NotImplication,
                format!(
                    "modus ponens: expected an implication `(→ P Q)`, got {}",
                    self.arena.rpn(implication.prop)
                ),
            ));
        }

        if args[0] != antecedent.prop {
            return Err(Error::new(
                ErrorKind::MpMismatch,
                format!(
                    "modus ponens: antecedent mismatch\n  expected: {}\n  found:    {}",
                    self.arena.rpn(args[0]),
                    self.arena.rpn(antecedent.prop)
                ),
            ));
        }

        let consequent = args[1];
        let hyps = self.union_hyps(antecedent.hyps, implication.hyps);
        self.make_with(consequent, hyps)
    }

    /// Congruence: from `⊢ a = b`, conclude `⊢ a x = b x`.
    ///
    /// This is the Leibniz replacement principle under application.  It is
    /// needed to reduce a combinator prefix with extra spine arguments, e.g.
    /// from `I f = f` derive `I f x = f x`.  The conclusion is sort-checked;
    /// applying a non-function is rejected as ill-sorted.
    pub fn congr(&mut self, equation: &Thm, argument: TermId) -> Result<Thm, Error> {
        self.check(equation)?;
        let (lhs, rhs) = self.eq_parts(equation.prop)?;
        let left_app = self.app1(lhs, argument);
        let right_app = self.app1(rhs, argument);
        let prop = self.eq_term(left_app, right_app);
        self.make_with(prop, equation.hyps)
    }

    /// Function congruence: from `⊢ a = b`, conclude `⊢ f a = f b`.
    ///
    /// This is the other direction of Leibniz replacement.  It is the standard
    /// way to lift an equation under a fixed function (for example
    /// `a + 0 = a` to `succ (a + 0) = succ a`) without a reflexivity/rewrite
    /// detour.  The conclusion is sort-checked, so a non-function `f` is
    /// rejected.
    pub fn congr_fun(&mut self, equation: &Thm, function: TermId) -> Result<Thm, Error> {
        self.check(equation)?;
        let (lhs, rhs) = self.eq_parts(equation.prop)?;
        let left_app = self.app1(function, lhs);
        let right_app = self.app1(function, rhs);
        let prop = self.eq_term(left_app, right_app);
        self.make_with(prop, equation.hyps)
    }

    /// Rewrites the first occurrence of the equation's left-hand side in the
    /// target theorem.
    ///
    /// Occurrences are visited in deterministic root-first, left-to-right
    /// order (pre-order): the whole proposition first, then its arguments from
    /// left to right.  Operators (application heads) are not subterm
    /// positions.
    pub fn rewrite(&mut self, equation: &Thm, target: &Thm) -> Result<Thm, Error> {
        self.check(equation)?;
        self.check(target)?;

        let (lhs, rhs) = self.eq_parts(equation.prop)?;
        match self.replace_first(target.prop, lhs, rhs) {
            Some(prop) => {
                let hyps = self.union_hyps(equation.hyps, target.hyps);
                self.make_with(prop, hyps)
            }
            None => Err(Error::new(
                ErrorKind::RewriteNoMatch,
                format!(
                    "rewrite: no occurrence of LHS {} in {}",
                    self.arena.rpn(lhs),
                    self.arena.rpn(target.prop)
                ),
            )),
        }
    }

    /// Rewrites the subterm at an explicit application path.
    ///
    /// `path` is a sequence of argument indices: at each step `0` selects the
    /// first argument, `1` the second, and so on.  An empty path selects the
    /// proposition itself.
    pub fn rewrite_at(&mut self, equation: &Thm, target: &Thm, path: &[u32]) -> Result<Thm, Error> {
        self.check(equation)?;
        self.check(target)?;

        let (lhs, rhs) = self.eq_parts(equation.prop)?;
        let prop = self.replace_at(target.prop, path, lhs, rhs)?;
        let hyps = self.union_hyps(equation.hyps, target.hyps);
        self.make_with(prop, hyps)
    }

    /// Universal generalization (∀-introduction) over an eigenparameter.
    ///
    /// From a theorem proving `pred(param)` conclude `∀pred`, provided
    ///
    /// 1. `param` is an atom,
    /// 2. `param` is not one of the reserved constants (`0`, `succ`, `+`, `=`,
    ///    `→`, `∀`, `∃`, `≤`, `<`, `natp`, `I`, `K`, `B`, `C`, `S`, `Φ`,
    ///    `False`),
    /// 3. `pred(param)` is exactly the theorem's proposition,
    /// 4. `param` does not occur in `pred` (the eigenvariable condition), and
    /// 5. `param` does not occur in any undischarged hypothesis of the
    ///    derivation (the open-derivation side condition).
    ///
    /// The sort gate additionally requires `pred : D → Prop` and explicitly
    /// constrains `param : D`, where `D` is the current theory's individual
    /// domain (`Nat` in PA, `Set` in ZF/ZFC).  There is no mutable context: the
    /// rule consumes one derivation and returns one more derivation with the
    /// same hypothesis set.  See `docs/design.md`.
    pub fn forall_intro(&mut self, pred: TermId, param: TermId, thm: &Thm) -> Result<Thm, Error> {
        self.check(thm)?;

        let Some(atom) = self.arena.as_atom(param) else {
            return Err(Error::new(
                ErrorKind::NotAParameter,
                format!(
                    "forall_intro: the generalized argument {} is not an atom",
                    self.arena.rpn(param)
                ),
            ));
        };

        if self.is_builtin(atom) {
            return Err(Error::new(
                ErrorKind::NotAParameter,
                format!(
                    "forall_intro: cannot generalize over the reserved constant `{}`",
                    self.arena.atom_name(atom)
                ),
            ));
        }

        let instance = self.app1(pred, param);
        if instance != thm.prop {
            return Err(Error::new(
                ErrorKind::NotAnInstance,
                format!(
                    "forall_intro: the proof is not the predicate at the parameter\n  predicate applied to `{}`: {}\n  proof:                          {}",
                    self.arena.atom_name(atom),
                    self.arena.rpn(instance),
                    self.arena.rpn(thm.prop)
                ),
            ));
        }

        self.ensure_absent_from_term("forall_intro", atom, pred, "the predicate")?;
        self.ensure_absent_from_hyps("forall_intro", atom, thm.hyps)?;

        let prop = self.forall(pred);
        self.make_with_domain(prop, thm.hyps, param)
    }

    /// Existential elimination over an eigenparameter.
    ///
    /// From
    ///
    /// ```text
    /// Γ₁ ⊢ ∃p          Γ₂ ⊢ p x → q
    /// ```
    ///
    /// conclude `Γ₁ ∪ Γ₂ ⊢ q`, provided
    ///
    /// 1. `x` is an atom and not a reserved constant,
    /// 2. `x` does not occur in `p` (the witness predicate is fixed),
    /// 3. `x` does not occur in `q` (the conclusion is independent of the
    ///    witness), and
    /// 4. `x` does not occur in `Γ₁ ∪ Γ₂` (the open-derivation side
    ///    condition).
    ///
    /// This is the dual of [`Kernel::forall_intro`]; both rules share
    /// [`Kernel::ensure_absent_from_term`] and
    /// [`Kernel::ensure_absent_from_hyps`].  It is the primitive form of the
    /// usual Hilbert ∃-elimination schema: generalizing `p x → q` over the
    /// eigenparameter `x` yields the `∀` premise, and two modus ponens steps
    /// yield `q`.  Keeping it primitive avoids a kernel normalizer for the
    /// combinator-encoded predicate.
    pub fn ex_elim(
        &mut self,
        pred: TermId,
        param: TermId,
        conclusion: TermId,
        exists: &Thm,
        body: &Thm,
    ) -> Result<Thm, Error> {
        self.check(exists)?;
        self.check(body)?;

        let Some(atom) = self.arena.as_atom(param) else {
            return Err(Error::new(
                ErrorKind::NotAParameter,
                format!(
                    "ex_elim: the witness argument {} is not an atom",
                    self.arena.rpn(param)
                ),
            ));
        };

        if self.is_builtin(atom) {
            return Err(Error::new(
                ErrorKind::NotAParameter,
                format!(
                    "ex_elim: cannot eliminate over the reserved constant `{}`",
                    self.arena.atom_name(atom)
                ),
            ));
        }

        let expected_exists = self.exists(pred);
        if exists.prop != expected_exists {
            return Err(Error::new(
                ErrorKind::NotAnInstance,
                format!(
                    "ex_elim: the first premise is not the existential of the predicate\n  expected: {}\n  found:    {}",
                    self.arena.rpn(expected_exists),
                    self.arena.rpn(exists.prop)
                ),
            ));
        }

        let instance = self.app1(pred, param);
        let expected_body = self.imp(instance, conclusion);
        if body.prop != expected_body {
            return Err(Error::new(
                ErrorKind::NotAnInstance,
                format!(
                    "ex_elim: the second premise is not `p x → q`\n  expected: {}\n  found:    {}",
                    self.arena.rpn(expected_body),
                    self.arena.rpn(body.prop)
                ),
            ));
        }

        let hyps = self.union_hyps(exists.hyps, body.hyps);
        self.ensure_absent_from_term("ex_elim", atom, pred, "the predicate")?;
        self.ensure_absent_from_term("ex_elim", atom, conclusion, "the conclusion")?;
        self.ensure_absent_from_hyps("ex_elim", atom, hyps)?;

        self.make_with_domain(conclusion, hyps, param)
    }

    // ------------------------------------------------------------------
    // Hilbert deduction: explicit hypothesis sets, no mutable context
    // ------------------------------------------------------------------

    /// Introduces a temporary hypothesis: `{P} ⊢ P`.
    ///
    /// The hypothesis is carried explicitly on the returned derivation.  It
    /// cannot be used as a closed theorem until [`Kernel::deduct`] discharges
    /// it and [`Kernel::close`] confirms that no hypotheses remain.
    pub fn assume(&mut self, prop: TermId) -> Result<Thm, Error> {
        let hyps = self.intern_sorted_hyps(&[prop]);
        self.make_with(prop, hyps)
    }

    /// Discharges one hypothesis: from `Γ ∪ {H} ⊢ P`, conclude
    /// `Γ ⊢ H → P`.
    ///
    /// `H` must be one of the derivation's undischarged hypotheses.  The rule
    /// is the deduction theorem, kept as a primitive kernel rule; the
    /// hypothesis set remains explicit data on the resulting node.
    pub fn deduct(&mut self, thm: &Thm, hypothesis: TermId) -> Result<Thm, Error> {
        self.check(thm)?;

        let hypotheses = self.hyps(thm.hyps);
        let Ok(index) = hypotheses.binary_search(&hypothesis) else {
            let rendered = hypotheses
                .iter()
                .map(|hyp| self.arena.rpn(*hyp))
                .collect::<Vec<_>>();
            return Err(Error::new(
                ErrorKind::NotAHypothesis,
                format!(
                    "deduct: `{}` is not an undischarged hypothesis\n  hypotheses: [{}]",
                    self.arena.rpn(hypothesis),
                    rendered.join(", ")
                ),
            ));
        };

        let mut remaining = Vec::with_capacity(hypotheses.len() - 1);
        remaining.extend_from_slice(&hypotheses[..index]);
        remaining.extend_from_slice(&hypotheses[index + 1..]);
        let hyps = self.intern_sorted_hyps(&remaining);
        let prop = self.imp(hypothesis, thm.prop);
        self.make_with(prop, hyps)
    }

    /// Closes a derivation: `Γ ⊢ P` is accepted only when `Γ = ∅`.
    pub fn close(&self, thm: &Thm) -> Result<Thm, Error> {
        self.check(thm)?;
        if thm.hyps == 0 {
            return Ok(*thm);
        }
        let hypotheses = self
            .hyps(thm.hyps)
            .iter()
            .map(|hyp| self.arena.rpn(*hyp))
            .collect::<Vec<_>>();
        Err(Error::new(
            ErrorKind::OpenDerivation,
            format!(
                "close: the derivation still has undischarged hypotheses\n  hypotheses: [{}]",
                hypotheses.join(", ")
            ),
        ))
    }

    fn replace_first(&mut self, term: TermId, lhs: TermId, rhs: TermId) -> Option<TermId> {
        if !self.search.find(&self.arena, &[term], |t| t == lhs) {
            return None;
        }
        let mut result = rhs;
        for &(parent, index) in self.search.path.iter().rev() {
            result = self.arena.replace_arg(parent, index, result);
        }
        Some(result)
    }

    fn replace_at(
        &mut self,
        term: TermId,
        path: &[u32],
        lhs: TermId,
        rhs: TermId,
    ) -> Result<TermId, Error> {
        let Some((index, rest)) = path.split_first() else {
            if term == lhs {
                return Ok(rhs);
            }
            return Err(Error::new(
                ErrorKind::PathMismatch,
                format!(
                    "rewrite_at: path {} points at {}, expected {}",
                    Self::render_path(path),
                    self.arena.rpn(term),
                    self.arena.rpn(lhs)
                ),
            ));
        };

        let Some((_, args)) = self.arena.as_app(term) else {
            return Err(Error::new(
                ErrorKind::PathOutOfRange,
                format!(
                    "rewrite_at: path {} descends past the atom {}",
                    Self::render_path(path),
                    self.arena.rpn(term)
                ),
            ));
        };

        let index = *index as usize;
        if index >= args.len() {
            return Err(Error::new(
                ErrorKind::PathOutOfRange,
                format!(
                    "rewrite_at: index {} out of range in {} (arity {})",
                    index,
                    self.arena.rpn(term),
                    args.len()
                ),
            ));
        }

        let replacement = self.replace_at(args[index], rest, lhs, rhs)?;
        Ok(self.arena.replace_arg(term, index, replacement))
    }

    // ------------------------------------------------------------------
    // equality and equivalence axioms
    // ------------------------------------------------------------------

    /// `⊢ a = a`.
    pub fn ax_eq_refl(&mut self, a: TermId) -> Result<Thm, Error> {
        let prop = self.eq_term(a, a);
        self.make(prop)
    }

    /// `⊢ (a = b) → (b = a)`.
    pub fn ax_eq_sym(&mut self, a: TermId, b: TermId) -> Result<Thm, Error> {
        let ab = self.eq_term(a, b);
        let ba = self.eq_term(b, a);
        let prop = self.imp(ab, ba);
        self.make(prop)
    }

    /// `⊢ (a = b) → ((b = c) → (a = c))`.
    pub fn ax_eq_trans(&mut self, a: TermId, b: TermId, c: TermId) -> Result<Thm, Error> {
        let ab = self.eq_term(a, b);
        let bc = self.eq_term(b, c);
        let ac = self.eq_term(a, c);
        let inner = self.imp(bc, ac);
        let prop = self.imp(ab, inner);
        self.make(prop)
    }

    /// `⊢ False → p` (ex falso). No theorem of `False` is introduced.
    pub fn ax_false_elim(&mut self, p: TermId) -> Result<Thm, Error> {
        let prop = self.imp(self.consts.falsity, p);
        self.make(prop)
    }

    /// `⊢ (p = q) → (p → q)`.
    pub fn ax_iff_left(&mut self, p: TermId, q: TermId) -> Result<Thm, Error> {
        let eq = self.eq_term(p, q);
        let imp = self.imp(p, q);
        let prop = self.imp(eq, imp);
        self.make(prop)
    }

    /// `⊢ (p = q) → (q → p)`.
    pub fn ax_iff_right(&mut self, p: TermId, q: TermId) -> Result<Thm, Error> {
        let eq = self.eq_term(p, q);
        let imp = self.imp(q, p);
        let prop = self.imp(eq, imp);
        self.make(prop)
    }

    /// Propositional extensionality: `⊢ (p → q) → ((q → p) → (p = q))`.
    ///
    /// This is the introduction counterpart of [`Kernel::ax_iff_left`] and
    /// [`Kernel::ax_iff_right`].  The intended model reads `Prop` as a set of
    /// truth values, so two propositions that imply each other are equal.
    /// Together the three schemas make `=` on propositions a complete
    /// equivalence: `p = q` iff both implications hold.
    pub fn ax_iff_intro(&mut self, p: TermId, q: TermId) -> Result<Thm, Error> {
        let pq = self.imp(p, q);
        let qp = self.imp(q, p);
        let eq = self.eq_term(p, q);
        let inner = self.imp(qp, eq);
        let prop = self.imp(pq, inner);
        self.make(prop)
    }

    /// Weakening / Hilbert A1: `⊢ p → (q → p)`.
    ///
    /// The deduction layer only discharges hypotheses that already occur in
    /// `Γ`.  This axiom supplies the missing vacuous-implication step: from a
    /// proof of `q`, `mp` with `ax_imp_1(q, p)` yields `p → q`.  The untrusted
    /// `weaken(@thm, P)` macro packages exactly that two-step derivation.
    pub fn ax_imp_1(&mut self, p: TermId, q: TermId) -> Result<Thm, Error> {
        let q_imp_p = self.imp(q, p);
        let prop = self.imp(p, q_imp_p);
        self.make(prop)
    }

    // ------------------------------------------------------------------
    // combinator axioms (point-free abstraction)
    // ------------------------------------------------------------------

    /// `⊢ I x = x`.
    pub fn ax_i(&mut self, x: TermId) -> Result<Thm, Error> {
        let lhs = self.app1(self.consts.comb_i, x);
        let prop = self.eq_term(lhs, x);
        self.make(prop)
    }

    /// `⊢ K x y = x`.
    pub fn ax_k(&mut self, x: TermId, y: TermId) -> Result<Thm, Error> {
        let lhs = self.app2(self.consts.comb_k, x, y);
        let prop = self.eq_term(lhs, x);
        self.make(prop)
    }

    /// `⊢ B f g x = f (g x)`.
    pub fn ax_b(&mut self, f: TermId, g: TermId, x: TermId) -> Result<Thm, Error> {
        let lhs = self.app(self.consts.comb_b, &[f, g, x]);
        let gx = self.app1(g, x);
        let rhs = self.app1(f, gx);
        let prop = self.eq_term(lhs, rhs);
        self.make(prop)
    }

    /// `⊢ C f x y = f y x`.
    pub fn ax_c(&mut self, f: TermId, x: TermId, y: TermId) -> Result<Thm, Error> {
        let lhs = self.app(self.consts.comb_c, &[f, x, y]);
        let fy = self.app1(f, y);
        let rhs = self.app1(fy, x);
        let prop = self.eq_term(lhs, rhs);
        self.make(prop)
    }

    /// `⊢ S f g x = f x (g x)`, polymorphic in input and result sorts.
    pub fn ax_s(&mut self, f: TermId, g: TermId, x: TermId) -> Result<Thm, Error> {
        let lhs = self.app(self.consts.comb_s, &[f, g, x]);
        let fx = self.app1(f, x);
        let gx = self.app1(g, x);
        let rhs = self.app1(fx, gx);
        let prop = self.eq_term(lhs, rhs);
        self.make(prop)
    }

    /// `⊢ Φ f g h x = f (g x) (h x)`.
    pub fn ax_phi(&mut self, f: TermId, g: TermId, h: TermId, x: TermId) -> Result<Thm, Error> {
        let lhs = self.app(self.consts.comb_phi, &[f, g, h, x]);
        let gx = self.app1(g, x);
        let hx = self.app1(h, x);
        let rhs = self.app2(f, gx, hx);
        let prop = self.eq_term(lhs, rhs);
        self.make(prop)
    }

    // ------------------------------------------------------------------
    // arithmetic axioms
    // ------------------------------------------------------------------

    /// `⊢ natp 0`.
    pub fn ax_natp_0(&mut self) -> Result<Thm, Error> {
        let prop = self.app1(self.consts.natp, self.consts.zero);
        self.make(prop)
    }

    /// `⊢ natp x → natp y → natp (x + y)`.
    pub fn ax_natp_plus(&mut self, x: TermId, y: TermId) -> Result<Thm, Error> {
        let nat_x = self.app1(self.consts.natp, x);
        let nat_y = self.app1(self.consts.natp, y);
        let sum = self.app2(self.consts.plus, x, y);
        let conclusion = self.app1(self.consts.natp, sum);
        let inner = self.imp(nat_y, conclusion);
        let prop = self.imp(nat_x, inner);
        self.make(prop)
    }

    /// `⊢ ∀x. natp x → natp (succ x)`.
    pub fn ax_natp_succ(&mut self) -> Result<Thm, Error> {
        let pred = self.natp_succ_pred();
        let prop = self.forall(pred);
        self.make(prop)
    }

    /// `⊢ ∀x. natp x → x + 0 = x`.
    pub fn ax_plus_0(&mut self) -> Result<Thm, Error> {
        let pred = self.plus_zero_pred();
        let prop = self.forall(pred);
        self.make(prop)
    }

    /// The successor recursion equation of addition:
    ///
    /// ```text
    /// ⊢ natp x → natp y → x + succ y = succ (x + y)
    /// ```
    ///
    /// Together with [`Kernel::ax_plus_0`] this is the usual recursive
    /// definition of `+` on the second argument.  Instantiating `x = 0`
    /// yields the left-zero rule `0 + succ y = succ (0 + y)`; `0 + 0 = 0`
    /// follows from `ax_plus_0` at `0` and `natp 0`.
    pub fn ax_plus_succ(&mut self, x: TermId, y: TermId) -> Result<Thm, Error> {
        let succ_y = self.app1(self.consts.succ, y);
        let lhs = self.app2(self.consts.plus, x, succ_y);
        let sum = self.app2(self.consts.plus, x, y);
        let rhs = self.app1(self.consts.succ, sum);

        let natp_x = self.app1(self.consts.natp, x);
        let natp_y = self.app1(self.consts.natp, y);
        let equation = self.eq_term(lhs, rhs);
        let guarded = self.imp(natp_y, equation);
        let prop = self.imp(natp_x, guarded);
        self.make(prop)
    }

    /// The induction schema instance for predicate `p`:
    ///
    /// ```text
    /// ⊢ p 0
    ///   → (∀x. natp x → (p x → p (succ x)))
    ///   → (∀x. natp x → p x)
    /// ```
    pub fn ax_nat_ind(&mut self, p: TermId) -> Result<Thm, Error> {
        let prop = self.nat_ind_formula(p);
        self.make(prop)
    }

    // ------------------------------------------------------------------
    // multiplication
    // ------------------------------------------------------------------

    /// The zero recursion equation of multiplication:
    /// `⊢ x * 0 = 0`.
    ///
    /// No `natp` guard is needed: the equation holds for every term, exactly
    /// like [`Kernel::ax_sub_0`], so a proof can rewrite `t * 0` away before
    /// establishing `natp t`.
    pub fn ax_mul_0(&mut self, x: TermId) -> Result<Thm, Error> {
        let lhs = self.mul_term(x, self.consts.zero);
        let prop = self.eq_term(lhs, self.consts.zero);
        self.make(prop)
    }

    /// The successor recursion equation of multiplication:
    ///
    /// ```text
    /// ⊢ natp x → natp y → x * succ y = x + x * y
    /// ```
    ///
    /// Together with [`Kernel::ax_mul_0`] this is the usual recursive
    /// definition of `*` on the second argument.  The right-hand side keeps the
    /// result inside the `Nat` fragment through `ax_natp_plus`, which is what
    /// makes an induction on the second factor work.
    pub fn ax_mul_succ(&mut self, x: TermId, y: TermId) -> Result<Thm, Error> {
        let succ_y = self.app1(self.consts.succ, y);
        let lhs = self.mul_term(x, succ_y);
        let product = self.mul_term(x, y);
        let rhs = self.app2(self.consts.plus, x, product);

        let natp_x = self.app1(self.consts.natp, x);
        let natp_y = self.app1(self.consts.natp, y);
        let equation = self.eq_term(lhs, rhs);
        let guarded = self.imp(natp_y, equation);
        let prop = self.imp(natp_x, guarded);
        self.make(prop)
    }

    /// `⊢ natp x → natp y → natp (x * y)`.
    pub fn ax_natp_mul(&mut self, x: TermId, y: TermId) -> Result<Thm, Error> {
        let nat_x = self.app1(self.consts.natp, x);
        let nat_y = self.app1(self.consts.natp, y);
        let product = self.mul_term(x, y);
        let conclusion = self.app1(self.consts.natp, product);
        let inner = self.imp(nat_y, conclusion);
        let prop = self.imp(nat_x, inner);
        self.make(prop)
    }

    /// `⊢ (∀p) → (p x)`.
    ///
    /// `p` is the body of the quantification; applying it to `x` extends the
    /// curried application spine.  The witness `x` is explicitly constrained to
    /// the current individual domain, even when `p` ignores it.
    pub fn ax_forall_inst(&mut self, p: TermId, x: TermId) -> Result<Thm, Error> {
        let univ = self.forall(p);
        let instance = self.app1(p, x);
        let prop = self.imp(univ, instance);
        self.make_with_domain(prop, 0, x)
    }

    /// Existential introduction: `⊢ (p x) → (∃ p)`.
    ///
    /// Any term `x` may serve as the witness.  The conclusion is the
    /// existential over the predicate term `p : D → Prop`, where `D` is the
    /// current individual domain; `x` is explicitly constrained to `D` even
    /// when `p` ignores it.  The kernel does not need a witness term stored in
    /// the proposition, because
    /// [`Kernel::ex_elim`] consumes an explicit eigenparameter derivation.
    pub fn ax_ex_intro(&mut self, pred: TermId, x: TermId) -> Result<Thm, Error> {
        let instance = self.app1(pred, x);
        let exists = self.exists(pred);
        let prop = self.imp(instance, exists);
        self.make_with_domain(prop, 0, x)
    }

    // ------------------------------------------------------------------
    // set theory axioms (ZF/ZFC only)
    // ------------------------------------------------------------------

    /// Extensionality, instantiated at the two set parameters `a` and `b`:
    ///
    /// ```text
    /// ⊢ (∀x. (x ∈ a = x ∈ b)) → a = b
    /// ```
    ///
    /// The antecedent is the fixed point-free predicate template applied to
    /// `a` and `b`; callers supply only the parameters, never a formula.  The
    /// equality of propositions `x ∈ a = x ∈ b` is the kernel's `=` on `Prop`.
    /// Rejected in PA and for non-`Set` arguments by the sort gate (with all
    /// sort bindings rolled back on failure).
    pub fn ax_ext(&mut self, a: TermId, b: TermId) -> Result<Thm, Error> {
        self.require_set_theory("ax_ext")?;
        let template = self.set_ext_template();
        let antecedent = self.app(template, &[a, b]);
        let equality = self.eq_term(a, b);
        let prop = self.imp(antecedent, equality);
        self.make(prop)
    }

    /// Empty set existence:
    ///
    /// ```text
    /// ⊢ ∃e Empty(e),   Empty(e) := ∀x. (x ∈ e → False)
    /// ```
    ///
    /// The predicate is the fixed point-free template, not a caller-supplied
    /// formula.  Rejected in PA; available in both ZF and ZFC.
    pub fn ax_empty(&mut self) -> Result<Thm, Error> {
        self.require_set_theory("ax_empty")?;
        let pred = self.set_empty_template();
        let prop = self.exists(pred);
        self.make(prop)
    }

    /// Pairing, instantiated at the two set parameters `a` and `b`:
    ///
    /// ```text
    /// ⊢ ∃p Pair(a,b,p),
    ///   Pair(a,b,p) := ∀x. (x ∈ p = (x = a ∨ x = b))
    /// ```
    ///
    /// The predicate `Pair(a,b)` is the fixed point-free template applied to
    /// `a` and `b`; callers never provide a formula.  Rejected in PA and for
    /// non-`Set` arguments by the sort gate (with rollback on failure).
    pub fn ax_pair(&mut self, a: TermId, b: TermId) -> Result<Thm, Error> {
        self.require_set_theory("ax_pair")?;
        let template = self.set_pair_template();
        let pred = self.app(template, &[a, b]);
        let prop = self.exists(pred);
        self.make(prop)
    }

    /// Separation, instantiated at a set `a` and a first-order predicate `p`:
    ///
    /// ```text
    /// ⊢ ∃b ∀x. (x ∈ b ↔ (x ∈ a ∧ P(x)))
    /// ```
    ///
    /// `p` is the predicate term of sort `Set -> Prop`.  The conclusion is
    /// built from the fixed point-free template applied to the *original*
    /// `a` and `p`; the trusted mode checker validates `p` on a fresh internal
    /// set variable using only first-order set-theory syntax after restricted
    /// `I`/`K`/`B`/`C`/`S` head reduction.  Every non-built-in free parameter
    /// occurring anywhere in `a` or `p` (including erased `K` arguments) must
    /// resolve to `Set`.  All validation and the final sort gate share one
    /// transaction; a failure rolls back all sort bindings and produces no
    /// theorem.  Rejected in PA before any sort inference.
    pub fn ax_sep(&mut self, a: TermId, p: TermId) -> Result<Thm, Error> {
        self.require_set_theory("ax_sep")?;
        let template = self.set_sep_template();
        let pred = self.app(template, &[a, p]);
        let prop = self.exists(pred);
        self.make_mode_checked(prop, |kernel| {
            kernel.check_mode_sort(a, Ty::Set, "separation set parameter")?;
            kernel.check_mode_sort(p, Ty::arrow(Ty::Set, Ty::Prop), "separation predicate")?;
            let mut budget = ModeBudget::new();
            let external_sets = kernel.collect_mode_set_atoms(&[a, p], &mut budget)?;
            let consts = kernel.consts;
            let mut checker = ModeChecker::new(&mut kernel.arena, consts, external_sets, budget);
            checker.check_predicate_application(p, 1)
        })
    }

    /// Replacement, instantiated at a set `a` and a first-order relation `r`:
    ///
    /// ```text
    /// ⊢ (∀x. (x ∈ a → ∃!y. R(x, y))) →
    ///     ∃b ∀y. (y ∈ b ↔ ∃x. (x ∈ a ∧ R(x, y)))
    /// ```
    ///
    /// The premise and image are fixed point-free templates applied to the
    /// original `a` and `r`; the conclusion is their top-level implication.
    /// `r` must have sort `Set -> Set -> Prop` and pass the same trusted
    /// first-order mode checker as [`Kernel::ax_sep`], instantiated on two
    /// fresh internal set variables.  Transactional rollback and PA rejection
    /// are identical to `ax_sep`.
    pub fn ax_repl(&mut self, a: TermId, r: TermId) -> Result<Thm, Error> {
        self.require_set_theory("ax_repl")?;
        let prem_template = self.set_repl_prem_template();
        let image_template = self.set_repl_img_template();
        let premise = self.app(prem_template, &[a, r]);
        let image = self.app(image_template, &[a, r]);
        let prop = self.imp(premise, image);
        self.make_mode_checked(prop, |kernel| {
            kernel.check_mode_sort(a, Ty::Set, "replacement set parameter")?;
            kernel.check_mode_sort(
                r,
                Ty::arrow(Ty::Set, Ty::arrow(Ty::Set, Ty::Prop)),
                "replacement relation",
            )?;
            let mut budget = ModeBudget::new();
            let external_sets = kernel.collect_mode_set_atoms(&[a, r], &mut budget)?;
            let consts = kernel.consts;
            let mut checker = ModeChecker::new(&mut kernel.arena, consts, external_sets, budget);
            checker.check_predicate_application(r, 2)
        })
    }

    /// Union, instantiated at a set `a`:
    ///
    /// ```text
    /// ⊢ ∃u ∀x. (x ∈ u = ∃y. (y ∈ a ∧ x ∈ y))
    /// ```
    ///
    /// The predicate is the fixed point-free template applied to the original
    /// `a`; callers supply only the parameter.  Rejected in PA before any sort
    /// inference, and rejected for non-`Set` arguments by the sort gate (with
    /// all sort bindings rolled back on failure).
    pub fn ax_union(&mut self, a: TermId) -> Result<Thm, Error> {
        self.require_set_theory("ax_union")?;
        let template = self.set_union_pred_template();
        let pred = self.app(template, &[a]);
        let prop = self.exists(pred);
        self.make(prop)
    }

    /// Power set, instantiated at a set `a`:
    ///
    /// ```text
    /// ⊢ ∃p ∀x. (x ∈ p = ∀t. (t ∈ x → t ∈ a))
    /// ```
    ///
    /// The predicate is the fixed point-free template applied to the original
    /// `a`.  Rejected in PA before any sort inference, and rejected for
    /// non-`Set` arguments by the sort gate (with rollback on failure).
    pub fn ax_power(&mut self, a: TermId) -> Result<Thm, Error> {
        self.require_set_theory("ax_power")?;
        let template = self.set_power_pred_template();
        let pred = self.app(template, &[a]);
        let prop = self.exists(pred);
        self.make(prop)
    }

    /// Infinity:
    ///
    /// ```text
    /// ⊢ ∃i Ind(i),
    ///   Ind(i) := (∃e. (e ∈ i ∧ Empty(e))) ∧
    ///             ∀x. (x ∈ i → ∃s. (s ∈ i ∧ Succ(x,s)))
    /// ```
    ///
    /// The predicate is the closed fixed point-free template built from the
    /// closed `Empty` and `Succ` templates.  Rejected in PA before any sort
    /// inference; available in both ZF and ZFC.
    pub fn ax_infinity(&mut self) -> Result<Thm, Error> {
        self.require_set_theory("ax_infinity")?;
        let pred = self.set_ind_template();
        let prop = self.exists(pred);
        self.make(prop)
    }

    /// Foundation (regularity), instantiated at a set `a`:
    ///
    /// ```text
    /// ⊢ NonEmpty(a) → Regular(a),
    ///   NonEmpty(a) := ∃x. x ∈ a,
    ///   Regular(a)  := ∃x. (x ∈ a ∧ ¬∃y. (y ∈ x ∧ y ∈ a))
    /// ```
    ///
    /// Both sides are fixed point-free templates applied to the original `a`.
    /// Rejected in PA before any sort inference, and rejected for non-`Set`
    /// arguments by the sort gate (with rollback on failure).
    pub fn ax_foundation(&mut self, a: TermId) -> Result<Thm, Error> {
        self.require_set_theory("ax_foundation")?;
        let nonempty_template = self.set_nonempty_template();
        let regular_template = self.set_regular_template();
        let nonempty = self.app(nonempty_template, &[a]);
        let regular = self.app(regular_template, &[a]);
        let prop = self.imp(nonempty, regular);
        self.make(prop)
    }

    /// Choice, instantiated at a set `f` (ZFC only):
    ///
    /// ```text
    /// ⊢ Prem(f) → ∃c. Sel(f, c),
    ///   Prem(f) := NonEmpty(f) ∧ Disjoint(f),
    ///   NonEmpty(f) := ∀a. (a ∈ f → ∃x. x ∈ a),
    ///   Disjoint(f) := ∀a. (a ∈ f → ∀b. (b ∈ f →
    ///                    (a = b ∨ (∃x. (x ∈ a ∧ x ∈ b)) → False))),
    ///   Sel(f, c) := ∀a. (a ∈ f → ∃x. (x ∈ a ∧ x ∈ c ∧
    ///                   ∀y. ((y ∈ a ∧ y ∈ c) → y = x)))
    /// ```
    ///
    /// The premise and selector are fixed point-free templates applied to the
    /// original `f`; the conclusion is their top-level implication.  `c` is
    /// bound by the selector existential, so callers never supply it.  `f`
    /// must be a `Set`; non-`Set` or ill-sorted arguments are rejected by the
    /// sort gate with all sort bindings rolled back on failure.  Both PA and ZF
    /// reject the call before any sort inference, so it can never pin a
    /// parameter or sort variable.
    pub fn ax_choice(&mut self, f: TermId) -> Result<Thm, Error> {
        self.require_zfc("ax_choice")?;
        let (prem_template, sel_template) = self.choice_axiom_templates();
        let premise = self.app(prem_template, &[f]);
        let selector = self.app(sel_template, &[f]);
        let conclusion = self.exists(selector);
        let prop = self.imp(premise, conclusion);
        self.make(prop)
    }

    // ------------------------------------------------------------------
    // primitive order relations
    // ------------------------------------------------------------------

    /// `⊢ x ≤ x`.
    pub fn ax_le_refl(&mut self, x: TermId) -> Result<Thm, Error> {
        let prop = self.le_term(x, x);
        self.make(prop)
    }

    /// `⊢ 0 ≤ x`.
    pub fn ax_le_zero(&mut self, x: TermId) -> Result<Thm, Error> {
        let prop = self.le_term(self.consts.zero, x);
        self.make(prop)
    }

    /// `⊢ x ≤ succ x`.
    pub fn ax_le_succ(&mut self, x: TermId) -> Result<Thm, Error> {
        let succ_x = self.app1(self.consts.succ, x);
        let prop = self.le_term(x, succ_x);
        self.make(prop)
    }

    /// `⊢ x ≤ y → y ≤ z → x ≤ z`.
    pub fn ax_le_trans(&mut self, x: TermId, y: TermId, z: TermId) -> Result<Thm, Error> {
        let xy = self.le_term(x, y);
        let yz = self.le_term(y, z);
        let xz = self.le_term(x, z);
        let inner = self.imp(yz, xz);
        let prop = self.imp(xy, inner);
        self.make(prop)
    }

    /// `⊢ x ≤ y → y ≤ x → x = y`.
    pub fn ax_le_antisym(&mut self, x: TermId, y: TermId) -> Result<Thm, Error> {
        let xy = self.le_term(x, y);
        let yx = self.le_term(y, x);
        let eq = self.eq_term(x, y);
        let inner = self.imp(yx, eq);
        let prop = self.imp(xy, inner);
        self.make(prop)
    }

    /// `⊢ x ≤ y → succ x ≤ succ y` (successor is monotone for `≤`).
    pub fn ax_le_succ_congr(&mut self, x: TermId, y: TermId) -> Result<Thm, Error> {
        let xy = self.le_term(x, y);
        let sx = self.app1(self.consts.succ, x);
        let sy = self.app1(self.consts.succ, y);
        let sxsy = self.le_term(sx, sy);
        let prop = self.imp(xy, sxsy);
        self.make(prop)
    }

    /// `⊢ succ x ≤ succ y → x ≤ y` (successor is reflected by `≤`).
    pub fn ax_le_succ_reflect(&mut self, x: TermId, y: TermId) -> Result<Thm, Error> {
        let sx = self.app1(self.consts.succ, x);
        let sy = self.app1(self.consts.succ, y);
        let sxsy = self.le_term(sx, sy);
        let xy = self.le_term(x, y);
        let prop = self.imp(sxsy, xy);
        self.make(prop)
    }

    /// `⊢ x < y → succ x ≤ y`.
    pub fn ax_lt_le_succ(&mut self, x: TermId, y: TermId) -> Result<Thm, Error> {
        let lt = self.lt_term(x, y);
        let succ_x = self.app1(self.consts.succ, x);
        let le = self.le_term(succ_x, y);
        let prop = self.imp(lt, le);
        self.make(prop)
    }

    /// `⊢ succ x ≤ y → x < y`.
    pub fn ax_le_succ_lt(&mut self, x: TermId, y: TermId) -> Result<Thm, Error> {
        let succ_x = self.app1(self.consts.succ, x);
        let le = self.le_term(succ_x, y);
        let lt = self.lt_term(x, y);
        let prop = self.imp(le, lt);
        self.make(prop)
    }

    /// `⊢ x < 0 → False` (no natural number is below zero).
    pub fn ax_not_lt_zero(&mut self, x: TermId) -> Result<Thm, Error> {
        let lt = self.lt_term(x, self.consts.zero);
        let prop = self.imp(lt, self.consts.falsity);
        self.make(prop)
    }

    /// `⊢ x ≤ y → x + z ≤ y + z` (right addition monotonicity).
    pub fn ax_le_plus(&mut self, x: TermId, y: TermId, z: TermId) -> Result<Thm, Error> {
        let xy = self.le_term(x, y);
        let xz = self.app2(self.consts.plus, x, z);
        let yz = self.app2(self.consts.plus, y, z);
        let le = self.le_term(xz, yz);
        let prop = self.imp(xy, le);
        self.make(prop)
    }

    /// `⊢ x + z ≤ y + z → x ≤ y` (right addition cancellation).
    pub fn ax_le_plus_cancel(&mut self, x: TermId, y: TermId, z: TermId) -> Result<Thm, Error> {
        let xz = self.app2(self.consts.plus, x, z);
        let yz = self.app2(self.consts.plus, y, z);
        let premise = self.le_term(xz, yz);
        let xy = self.le_term(x, y);
        let prop = self.imp(premise, xy);
        self.make(prop)
    }

    /// `⊢ x ≤ y → z + x ≤ z + y` (left addition monotonicity).
    pub fn ax_le_plus_left(&mut self, x: TermId, y: TermId, z: TermId) -> Result<Thm, Error> {
        let xy = self.le_term(x, y);
        let zx = self.app2(self.consts.plus, z, x);
        let zy = self.app2(self.consts.plus, z, y);
        let le = self.le_term(zx, zy);
        let prop = self.imp(xy, le);
        self.make(prop)
    }

    /// `⊢ z + x ≤ z + y → x ≤ y` (left addition cancellation).
    pub fn ax_le_plus_cancel_left(
        &mut self,
        x: TermId,
        y: TermId,
        z: TermId,
    ) -> Result<Thm, Error> {
        let zx = self.app2(self.consts.plus, z, x);
        let zy = self.app2(self.consts.plus, z, y);
        let premise = self.le_term(zx, zy);
        let xy = self.le_term(x, y);
        let prop = self.imp(premise, xy);
        self.make(prop)
    }

    // ------------------------------------------------------------------
    // truncated subtraction
    // ------------------------------------------------------------------

    /// `⊢ a - 0 = a`.
    pub fn ax_sub_0(&mut self, a: TermId) -> Result<Thm, Error> {
        let lhs = self.sub_term(a, self.consts.zero);
        let prop = self.eq_term(lhs, a);
        self.make(prop)
    }

    /// `⊢ 0 - b = 0`.
    pub fn ax_sub_zero(&mut self, b: TermId) -> Result<Thm, Error> {
        let lhs = self.sub_term(self.consts.zero, b);
        let prop = self.eq_term(lhs, self.consts.zero);
        self.make(prop)
    }

    /// `⊢ succ a - succ b = a - b`.
    pub fn ax_sub_succ(&mut self, a: TermId, b: TermId) -> Result<Thm, Error> {
        let succ_a = self.app1(self.consts.succ, a);
        let succ_b = self.app1(self.consts.succ, b);
        let lhs = self.sub_term(succ_a, succ_b);
        let rhs = self.sub_term(a, b);
        let prop = self.eq_term(lhs, rhs);
        self.make(prop)
    }

    /// `⊢ natp a → natp b → natp (a - b)`.
    pub fn ax_natp_sub(&mut self, a: TermId, b: TermId) -> Result<Thm, Error> {
        let nat_a = self.app1(self.consts.natp, a);
        let nat_b = self.app1(self.consts.natp, b);
        let sub = self.sub_term(a, b);
        let nat_sub = self.app1(self.consts.natp, sub);
        let inner = self.imp(nat_b, nat_sub);
        let prop = self.imp(nat_a, inner);
        self.make(prop)
    }

    /// `⊢ natp (succ x) → natp x` (predecessor closure).
    pub fn ax_natp_succ_inv(&mut self, x: TermId) -> Result<Thm, Error> {
        let succ_x = self.app1(self.consts.succ, x);
        let natp_succ = self.app1(self.consts.natp, succ_x);
        let natp_x = self.app1(self.consts.natp, x);
        let prop = self.imp(natp_succ, natp_x);
        self.make(prop)
    }

    /// `⊢ natp (x + y) → natp x → natp y` (right summand closure).
    pub fn ax_natp_plus_inv(&mut self, x: TermId, y: TermId) -> Result<Thm, Error> {
        let sum = self.app2(self.consts.plus, x, y);
        let nat_sum = self.app1(self.consts.natp, sum);
        let nat_x = self.app1(self.consts.natp, x);
        let nat_y = self.app1(self.consts.natp, y);
        let inner = self.imp(nat_x, nat_y);
        let prop = self.imp(nat_sum, inner);
        self.make(prop)
    }

    // ------------------------------------------------------------------
    // conjunction and disjunction
    // ------------------------------------------------------------------

    /// `⊢ p → q → (p ∧ q)`.
    pub fn ax_and_intro(&mut self, p: TermId, q: TermId) -> Result<Thm, Error> {
        let conjunction = self.and_term(p, q);
        let inner = self.imp(q, conjunction);
        let prop = self.imp(p, inner);
        self.make(prop)
    }

    /// `⊢ (p ∧ q) → p`.
    pub fn ax_and_left(&mut self, p: TermId, q: TermId) -> Result<Thm, Error> {
        let conjunction = self.and_term(p, q);
        let prop = self.imp(conjunction, p);
        self.make(prop)
    }

    /// `⊢ (p ∧ q) → q`.
    pub fn ax_and_right(&mut self, p: TermId, q: TermId) -> Result<Thm, Error> {
        let conjunction = self.and_term(p, q);
        let prop = self.imp(conjunction, q);
        self.make(prop)
    }

    /// `⊢ p → (p ∨ q)`.
    pub fn ax_or_intro_left(&mut self, p: TermId, q: TermId) -> Result<Thm, Error> {
        let or = self.or_term(p, q);
        let prop = self.imp(p, or);
        self.make(prop)
    }

    /// `⊢ q → (p ∨ q)`.
    pub fn ax_or_intro_right(&mut self, p: TermId, q: TermId) -> Result<Thm, Error> {
        let or = self.or_term(p, q);
        let prop = self.imp(q, or);
        self.make(prop)
    }

    /// `⊢ (p ∨ q) → (p → r) → (q → r) → r`.
    pub fn ax_or_elim(&mut self, p: TermId, q: TermId, r: TermId) -> Result<Thm, Error> {
        let or = self.or_term(p, q);
        let pr = self.imp(p, r);
        let qr = self.imp(q, r);
        let inner = self.imp(qr, r);
        let body = self.imp(pr, inner);
        let prop = self.imp(or, body);
        self.make(prop)
    }

    /// The classical law of excluded middle: `⊢ p ∨ ¬p`.
    ///
    /// This is the **only** classical axiom.  It is valid under the two-valued
    /// reading of `Prop` that the rest of the axioms already assume, but it is
    /// not available in constructive reasoning, and it is not derivable from
    /// the other schemas.  The script executor refuses to use it unless the
    /// script declares `classical` at the top, which keeps the constructive
    /// subset of a library auditable; the axiom itself is sound either way.
    pub fn ax_lem(&mut self, p: TermId) -> Result<Thm, Error> {
        let negated = self.imp(p, self.consts.falsity);
        let prop = self.or_term(p, negated);
        self.make(prop)
    }

    /// `⊢ (succ 0 = 0) → False` (successor is nonzero).
    pub fn ax_succ_ne_zero(&mut self) -> Result<Thm, Error> {
        let succ_zero = self.app1(self.consts.succ, self.consts.zero);
        let equality = self.eq_term(succ_zero, self.consts.zero);
        let prop = self.imp(equality, self.consts.falsity);
        self.make(prop)
    }

    /// `⊢ (succ x = succ y) → (x = y)` (successor is injective).
    pub fn ax_succ_injective(&mut self, x: TermId, y: TermId) -> Result<Thm, Error> {
        let sx = self.app1(self.consts.succ, x);
        let sy = self.app1(self.consts.succ, y);
        let premise = self.eq_term(sx, sy);
        let conclusion = self.eq_term(x, y);
        let prop = self.imp(premise, conclusion);
        self.make(prop)
    }

    // ------------------------------------------------------------------
    // point-free arithmetic formulas (safe term constructors)
    // ------------------------------------------------------------------

    /// `λx. natp (succ x)` as `Φ → natp (B natp succ)`.
    ///
    /// Applied to `x` this is `natp x → natp (succ x)`.
    pub fn natp_succ_pred(&mut self) -> TermId {
        let step = self.app2(self.consts.comb_b, self.consts.natp, self.consts.succ);
        self.app(
            self.consts.comb_phi,
            &[self.consts.imp, self.consts.natp, step],
        )
    }

    /// `λx. natp x → x + 0 = x` as `Φ → natp (Φ = (C + 0) I)`.
    pub fn plus_zero_pred(&mut self) -> TermId {
        let plus_zero = self.app2(self.consts.comb_c, self.consts.plus, self.consts.zero);
        let body = self.app(
            self.consts.comb_phi,
            &[self.consts.eq, plus_zero, self.consts.comb_i],
        );
        self.app(
            self.consts.comb_phi,
            &[self.consts.imp, self.consts.natp, body],
        )
    }

    /// `λx. 0 + x = x` as `Φ = (+ 0) I`.
    ///
    /// Here `(+ 0)` is the partial application `λx. 0 + x`, i.e. the term
    /// `App(+, [0])`.  This is the induction predicate `p` used by
    /// `examples/zero_plus_universal.zp`; the guarded target predicate is
    /// `Φ → natp p`, i.e. `λx. natp x → 0 + x = x`.
    pub fn zero_plus_pred(&mut self) -> TermId {
        let zero_plus = self.app1(self.consts.plus, self.consts.zero);
        self.app(
            self.consts.comb_phi,
            &[self.consts.eq, zero_plus, self.consts.comb_i],
        )
    }

    /// The induction formula for an arbitrary predicate term `p`.
    pub fn nat_ind_formula(&mut self, p: TermId) -> TermId {
        let base = self.app1(p, self.consts.zero);

        let succ_case = self.app2(self.consts.comb_b, p, self.consts.succ);
        let step_body = self.app(self.consts.comb_phi, &[self.consts.imp, p, succ_case]);
        let step_pred = self.app(
            self.consts.comb_phi,
            &[self.consts.imp, self.consts.natp, step_body],
        );
        let step = self.forall(step_pred);

        let target_pred = self.app(
            self.consts.comb_phi,
            &[self.consts.imp, self.consts.natp, p],
        );
        let conclusion = self.forall(target_pred);

        let step_to_conclusion = self.imp(step, conclusion);
        self.imp(base, step_to_conclusion)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_dag_search_is_linear_and_rewrites_only_the_first_occurrence() {
        let mut k = Kernel::new();
        let a = k.atom("a");
        let b = k.atom("b");
        let atom = k.arena.as_atom(b).unwrap();
        let and = k.consts.and;
        let mut tree = a;
        for _ in 0..22 {
            tree = k.app(and, &[tree, tree]);
        }
        assert!(!k.occurs_in(tree, atom));
        assert_eq!(k.replace_first(tree, b, a), None);
        let pair = k.app(and, &[b, b]);
        let root = k.app(and, &[tree, pair]);
        let expected_pair = k.app(and, &[a, b]);
        let expected = k.app(and, &[tree, expected_pair]);
        assert!(k.occurs_in(root, atom));
        k.search.epoch = u32::MAX;
        assert!(k.occurs_in(root, atom));
        assert_eq!(k.replace_first(root, b, a), Some(expected));
    }

    #[test]
    fn plain_inference_reuses_ground_sorts_within_one_check() {
        let mut k = Kernel::new();
        let mut p = k.atom("P");
        for _ in 0..20 {
            p = k.app(k.consts.and, &[p, p]);
        }
        let theorem = k.assume(p).expect("shared proposition is well-sorted");
        assert_eq!(k.hypotheses(&theorem).expect("hypotheses"), &[p]);
        k.assume(p)
            .expect("repeated check with a pinned parameter sort");
    }

    fn zero(k: &mut Kernel) -> TermId {
        k.consts().zero
    }

    #[test]
    fn theorem_from_other_kernel_is_rejected() {
        let mut a = Kernel::new();
        let mut b = Kernel::new();
        let z = zero(&mut a);
        let t = a.ax_eq_refl(z).expect("reflexivity");
        let err = b.rewrite(&t, &t).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ForeignTheorem);
    }

    #[test]
    fn mp_rejects_mismatched_antecedent() {
        let mut k = Kernel::new();
        let c = k.consts();
        let n0 = k.ax_natp_0().expect("natp 0");
        let imp = k.ax_forall_inst(c.natp, c.zero).expect("instantiation");
        let err = k.mp(&n0, &imp).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::MpMismatch);
    }

    #[test]
    fn congr_applies_a_proved_equation_to_the_remaining_spine() {
        let mut k = Kernel::new();
        let c = k.consts();
        let x = k.atom("x");

        // I natp = natp, then congr adds the extra argument x.
        let i_natp = k.app(c.comb_i, &[c.natp]);
        let eq = k.ax_i(c.natp).expect("I natp = natp");
        let applied = k.congr(&eq, x).expect("I natp x = natp x");
        let expected_lhs = k.app(c.comb_i, &[c.natp, x]);
        let expected_rhs = k.app1(c.natp, x);
        assert_eq!(applied.prop(), k.app(c.eq, &[expected_lhs, expected_rhs]));
        assert_eq!(k.hypotheses(&applied).expect("hypotheses"), &[]);
        assert_eq!(i_natp, k.app(c.comb_i, &[c.natp]));
    }

    #[test]
    fn congr_rejects_applying_a_non_function() {
        let mut k = Kernel::new();
        let c = k.consts();
        let eq = k.ax_eq_refl(c.zero).expect("0 = 0");
        let err = k.congr(&eq, c.zero).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::IllSorted);
    }

    #[test]
    fn rewrite_at_path_mismatch_is_rejected() {
        let mut k = Kernel::new();
        let c = k.consts();
        let sum = k.app(c.plus, &[c.zero, c.zero]);
        let prop = k.app(c.eq, &[sum, c.zero]);
        let target = k.make(prop).expect("sorted equation");
        let eq = k.ax_eq_refl(c.zero).expect("reflexivity");
        // Path [0] selects `(0 0 +)`, not `0`.
        let err = k.rewrite_at(&eq, &target, &[0]).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::PathMismatch);
    }

    #[test]
    fn forall_inst_shape_is_an_implication() {
        let mut k = Kernel::new();
        let c = k.consts();
        let p = k.atom("P");
        let thm = k.ax_forall_inst(p, c.zero).expect("instantiation");
        let univ = k.app(c.forall, &[p]);
        let instance = k.app(p, &[c.zero]);
        let expected = k.app(c.imp, &[univ, instance]);
        assert_eq!(thm.prop(), expected);
    }

    #[test]
    fn nat_ind_shape_has_base_and_quantified_step() {
        let mut k = Kernel::new();
        let c = k.consts();
        let p = k.atom("P");
        let thm = k.ax_nat_ind(p).expect("induction schema");
        let base = k.app(p, &[c.zero]);

        let (head, args) = k.as_app(thm.prop()).expect("induction is an implication");
        assert_eq!(k.atom_name(head), "→");
        let (base_actual, rest) = (args[0], args[1]);
        assert_eq!(base_actual, base);

        let (head, args) = k.as_app(rest).expect("step -> conclusion");
        assert_eq!(k.atom_name(head), "→");
        let (step, conclusion) = (args[0], args[1]);

        let (head, _) = k.as_app(step).expect("step is universally quantified");
        assert_eq!(k.atom_name(head), "∀");
        let (head, _) = k.as_app(conclusion).expect("conclusion is quantified");
        assert_eq!(k.atom_name(head), "∀");
    }

    #[test]
    fn rewrite_at_out_of_range_is_rejected() {
        let mut k = Kernel::new();
        let c = k.consts();
        let sum = k.app(c.plus, &[c.zero, c.zero]);
        let prop = k.app(c.eq, &[sum, c.zero]);
        let target = k.make(prop).expect("sorted equation");
        let eq = k.ax_eq_refl(c.zero).expect("reflexivity");
        let err = k.rewrite_at(&eq, &target, &[0, 5]).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::PathOutOfRange);
    }

    #[test]
    fn rewrite_at_explicit_path_rewrites_the_selected_subterm() {
        let mut k = Kernel::new();
        let c = k.consts();
        let i0 = k.app(c.comb_i, &[c.zero]);
        let natp_i0 = k.app1(c.natp, i0);
        let eq = k.ax_i(c.zero).expect("I 0 = 0");
        let prop = k.app(c.imp, &[natp_i0, natp_i0]);
        let target = k.make(prop).expect("sorted proposition");
        // `→` has arguments [natp (I 0), natp (I 0)]; path (0 0) selects the
        // `I 0` inside the antecedent.
        let rewritten = k
            .rewrite_at(&eq, &target, &[0, 0])
            .expect("rewrite at path 0.0");
        let natp_0 = k.app1(c.natp, c.zero);
        let expected = k.app(c.imp, &[natp_0, natp_i0]);
        assert_eq!(rewritten.prop(), expected);
    }

    #[test]
    fn eq_sym_followed_by_mp_reverses_an_equation() {
        let mut k = Kernel::new();
        let c = k.consts();
        let i0 = k.app(c.comb_i, &[c.zero]);
        let forward = k.ax_i(c.zero).expect("I 0 = 0");
        let sym = k.ax_eq_sym(i0, c.zero).expect("symmetry");
        let reversed = k.mp(&forward, &sym).expect("MP on symmetry");
        let expected = k.app(c.eq, &[c.zero, i0]);
        assert_eq!(reversed.prop(), expected);
    }

    #[test]
    fn rewrite_missing_lhs_is_rejected() {
        let mut k = Kernel::new();
        let c = k.consts();
        let expr = k.app1(c.natp, c.zero);
        let target = k.make(expr).expect("natp 0");
        let plus_term = k.app(c.plus, &[c.zero, c.zero]);
        let bogus = k.ax_eq_refl(plus_term).expect("reflexivity");
        let err = k.rewrite(&bogus, &target).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::RewriteNoMatch);
    }

    // ------------------------------------------------------------------
    // sort discipline
    // ------------------------------------------------------------------

    #[test]
    fn term_is_function_checks_arrow_sorts_without_side_effects() {
        let mut k = Kernel::new();
        let c = k.consts();
        let x = k.atom("x");

        assert!(k.term_is_function(c.natp));
        assert!(k.term_is_function(c.plus));
        let plus_zero = k.app(c.plus, &[c.zero]);
        assert!(k.term_is_function(plus_zero));
        assert!(!k.term_is_function(c.zero));
        let natp_zero = k.app(c.natp, &[c.zero]);
        assert!(!k.term_is_function(natp_zero));
        let bad = k.app(c.zero, &[c.zero]);
        assert!(!k.term_is_function(bad));

        // A failed/unknown query must not pin x's sort.
        assert!(!k.term_is_function(x));
        let natp_x = k.app(c.natp, &[x]);
        k.ensure_prop(natp_x).expect("x is still free to be Nat");
    }

    #[test]
    fn natp_applied_to_a_proposition_is_rejected() {
        let mut k = Kernel::new();
        let c = k.consts();
        let natp0 = k.app1(c.natp, c.zero);
        let bad = k.app1(c.natp, natp0); // natp (natp 0)
        let err = k.ax_eq_refl(bad).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::IllSorted);
        assert!(err.detail().contains("sort mismatch"), "{err}");
    }

    #[test]
    fn succ_applied_to_a_proposition_is_rejected() {
        let mut k = Kernel::new();
        let c = k.consts();
        let natp0 = k.app1(c.natp, c.zero);
        let bad = k.app1(c.succ, natp0); // succ (natp 0)
        let err = k.ax_eq_refl(bad).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::IllSorted);
    }

    #[test]
    fn a_parameter_cannot_change_sort_between_steps() {
        let mut k = Kernel::new();
        let c = k.consts();
        let x = k.atom("x");

        // Force x : Nat by using it under natp.
        let natp_x = k.app1(c.natp, x);
        k.ensure_prop(natp_x).expect("natp x is a proposition");

        // The same parameter used as a proposition must now fail.
        let bad = k.app(c.imp, &[x, x]);
        let err = k.ax_eq_refl(bad).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::IllSorted);
    }

    #[test]
    fn failed_sort_check_does_not_pollute_parameter_sort() {
        let mut k = Kernel::new();
        let c = k.consts();
        let x = k.atom("x");

        // Checking `natp (natp x)` unifies x : Nat while inferring the inner
        // argument, then fails at the outer `natp` (a Prop is not a Nat).
        let inner = k.app1(c.natp, x);
        let bad = k.app1(c.natp, inner);
        let err = k.ax_eq_refl(bad).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::IllSorted);

        // The rejected theorem must not have pinned x : Nat.  A *different*
        // sort must still be available, so x can be used as a proposition.
        let iff = k
            .ax_iff_left(x, x)
            .expect("x can still be a proposition after the failed check");
        assert_eq!(k.rpn(iff.prop()), "((x x =) (x x →) →)");
    }

    #[test]
    fn failed_sort_check_rolls_back_a_proposition_binding_too() {
        let mut k = Kernel::new();
        let c = k.consts();
        let x = k.atom("x");

        // Inferring `x = natp 0` pins x : Prop, then the outer `natp` rejects
        // the resulting proposition.
        let natp_0 = k.app1(c.natp, c.zero);
        let equation = k.app(c.eq, &[x, natp_0]);
        let bad = k.app1(c.natp, equation);
        let err = k.ax_eq_refl(bad).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::IllSorted);

        // x must still be free to be a Nat.
        let natp_x = k.app1(c.natp, x);
        k.ensure_prop(natp_x)
            .expect("x can still be a Nat after the failed check");
    }

    #[test]
    fn well_sorted_identity_instance_is_accepted() {
        let mut k = Kernel::new();
        let c = k.consts();
        let x = k.atom("x");
        let natp_x = k.app1(c.natp, x);
        let refl = k.ax_eq_refl(natp_x).expect("natp x = natp x");
        let iff = k.ax_iff_left(natp_x, natp_x).expect("iff left");
        let imp = k.mp(&refl, &iff).expect("natp x -> natp x");
        assert_eq!(k.rpn(imp.prop()), "((x natp) (x natp) →)");
    }

    // ------------------------------------------------------------------
    // universal generalization
    // ------------------------------------------------------------------

    #[test]
    fn forall_intro_packages_a_parameter() {
        let mut k = Kernel::new();
        let c = k.consts();
        let x = k.atom("x");
        let natp_x = k.app1(c.natp, x);

        // (natp x → natp x), then fold it into the point-free predicate.
        let refl = k.ax_eq_refl(natp_x).expect("reflexivity");
        let iff = k.ax_iff_left(natp_x, natp_x).expect("iff left");
        let id_imp = k.mp(&refl, &iff).expect("identity at x");

        let p_id = k.app(c.comb_phi, &[c.imp, c.natp, c.natp]);
        let p_x = k.app(p_id, &[x]);
        let phi = k.ax_phi(c.imp, c.natp, c.natp, x).expect("Φ unfold");
        let sym = k.ax_eq_sym(p_x, id_imp.prop()).expect("symmetry");
        let fold = k.mp(&phi, &sym).expect("fold equation");
        let folded = k.rewrite(&fold, &id_imp).expect("fold");

        let univ = k.forall_intro(p_id, x, &folded).expect("generalize");
        assert_eq!(k.rpn(univ.prop()), "((→ natp natp Φ) ∀)");
    }

    #[test]
    fn forall_intro_rejects_a_reserved_constant() {
        let mut k = Kernel::new();
        let c = k.consts();
        let n0 = k.ax_natp_0().expect("natp 0");
        let err = k.forall_intro(c.natp, c.zero, &n0).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::NotAParameter);
    }

    #[test]
    fn forall_intro_rejects_a_non_instance() {
        let mut k = Kernel::new();
        let c = k.consts();
        let x = k.atom("x");
        let n0 = k.ax_natp_0().expect("natp 0");
        let pred = k.app1(c.natp, x);
        let err = k.forall_intro(pred, x, &n0).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::NotAnInstance);
    }

    #[test]
    fn forall_intro_accepts_an_independent_predicate() {
        let mut k = Kernel::new();
        let c = k.consts();
        let x = k.atom("x");

        // pred = K (natp 0) is independent of x; pred x = K (natp 0) x.
        let natp_0 = k.app1(c.natp, c.zero);
        let pred = k.app1(c.comb_k, natp_0);
        let instance = k.app(pred, &[x]);

        // Derive the proposition `K (natp 0) x` from `natp 0` by rewriting
        // with the symmetry of the K axiom.
        let natp_zero = k.ax_natp_0().expect("natp 0");
        let k_ax = k.ax_k(natp_0, x).expect("K axiom");
        let sym = k.ax_eq_sym(instance, natp_0).expect("symmetry");
        // (K (natp 0) x = natp 0) -> (natp 0 = K (natp 0) x)
        let reverse = k.mp(&k_ax, &sym).expect("reverse the K equation");
        let rewritten = k
            .rewrite(&reverse, &natp_zero)
            .expect("rewrite natp 0 into K (natp 0) x");
        assert_eq!(rewritten.prop(), instance);

        // x does not occur in pred, so generalization is accepted.
        let univ = k
            .forall_intro(pred, x, &rewritten)
            .expect("generalize K (natp 0)");
        assert_eq!(k.rpn(univ.prop()), "(((0 natp) K) ∀)");
    }

    #[test]
    fn forall_intro_rejects_a_predicate_mentioning_the_parameter() {
        let mut k = Kernel::new();
        let c = k.consts();
        let x = k.atom("x");

        // `I x = x` is syntactically `pred x` for the *partial* application
        // pred = `(= (I x))`, which contains x.  The theorem matches the
        // instance, so only the eigenvariable condition can reject it.
        let i_x = k.app1(c.comb_i, x);
        let theorem = k.ax_i(x).expect("I x = x");
        let pred = k.app(c.eq, &[i_x]); // (= (I x))  : Nat -> Prop
        let err = k.forall_intro(pred, x, &theorem).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::NotFresh);
    }

    #[test]
    fn forall_intro_rejects_an_application_parameter() {
        let mut k = Kernel::new();
        let c = k.consts();
        let x = k.atom("x");
        let natp_x = k.app1(c.natp, x);
        let refl = k.ax_eq_refl(natp_x).expect("reflexivity");
        let iff = k.ax_iff_left(natp_x, natp_x).expect("iff left");
        let id_imp = k.mp(&refl, &iff).expect("identity at x");
        let param = k.app1(c.succ, x);
        let err = k.forall_intro(c.natp, param, &id_imp).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::NotAParameter);
    }
}
