# Global value numbering (GVN) and long-lived sessions

The kernel supports optional value numbering, and the untrusted runner supports sessions:

* **GVN** — every theorem-producing rule reuses an already-checked derivation
  when it can prove it has the same value, instead of checking it again;
* **sessions** — one `Kernel` and a cache of parsed imports across scripts.
  Since v0.23.1 checked replay results are local to a single root.

`zetaprover check` keeps the released behaviour (GVN off, one script per
process).  `--gvn` turns GVN on and `zetaprover batch` uses a session.

## Why the value numbers are free

A theorem is fully determined by two interned identifiers:

* its proposition — `TermId`, hash-consed in the arena, so equal propositions are
  the same integer;
* its hypothesis set — `HypSetId`, interned and canonically sorted.

So `(prop, hyps)` **is** a value number, and two steps that reach the same pair
reach the same theorem.  Nothing had to be invented for this; the proof DAG was
already value-numbered by construction.

## The two caches

`Kernel::enable_gvn()` turns on `crate::gvn::Gvn`. Both caches are keyed by
something the kernel already interns, so lookups are array
reads or one small hash.

| table | key | value | what a hit skips |
|---|---|---|---|
| derivations | `(prop, hyps)` | `Thm` | constructing the same value after validation |
| subterm sorts | subterm `TermId` | ground `Ty` | walking that subterm again |

Closed derivations (`Γ = ∅`, the overwhelming majority) live in a vector indexed
by `TermId`, so the common lookup is a bounds check and an array read.  Open
derivations go into a hash map keyed by the packed `(prop, hyps)` pair, with a
multiplicative hasher instead of SipHash (the key is two dense integers).

## Why it is sound

* The derivations table only ever returns a `Thm` that a kernel rule already
  produced in this run.  Reuse does not skip a check, it reuses a check's result.
* Only *successes* are cached, so a cached "sorted" verdict can never accept a
  proposition that failed the gate on its own merits.
* The subterm sort table stores only **ground** sorts — no unification variable —
  because a sort that still mentions a variable is not a value: it changes when
  the variable is bound.
* A sort transaction that rolls back (`sort_probe`, or a rejected rule) drops
  every sort-cache entry created inside it.  Without that, a probe such as
  `term_is_function` would leave `infer(a) = Nat` behind after unbinding `a`, and
  a later `assume(a)` would be rejected for no reason
  (`crates/zeta-core/tests/gvn.rs::a_rolled_back_probe_does_not_leak_a_cached_sort`
  fails if the invalidation is removed).

### Matching ordinary checking

The proposition gate runs before derivation lookup. A gate hit now means a
live ground `Prop` in the transaction-aware sort cache, not an independent
success bit. A previously unknown sort must still unify with `Prop`. Explicit
domain and mode checks remain mandatory. Within a frame, successful constraints
only refine earlier ones; rollback invalidates dependent entries. Diagnostics
number unresolved variables locally in first-use order, not by allocation ID,
because caching avoids allocations. Statistics and timings can still differ.

## Replay must be deterministic first

Sharing a replay across scripts only makes sense if replaying a module twice
produces **the same terms**.  It did not, for two independent reasons, and both
are now fixed:

* `fresh_atom` minted a fresh atom from a global counter for every `λ`-binder, so
  two replays of the same module produced structurally equal but
  identity-distinct terms.  Binder atoms are now minted per *replay world*
  (`Kernel::begin_world` / `end_world`): the world key is the module content
  digest (or `top` for a script), the counter restarts on world entry, and the
  atom is interned canonically per `(world, index)`.
* `scoped_atom` minted a fresh atom per *import site*, so `import left = M` and
  `import right = M` got different parameter atoms.  Parameter atoms are now
  canonical per `(module digest, parameter name)`.

The remaining caveat is honest and load-bearing: **elaboration is not a pure
function of the source.**  η-reduction of `B M I` consults `term_is_function`,
which reads the current sort state, so the same text can elaborate differently
depending on which parameter sorts are pinned at that moment.  A cached value
from a differently elaborated *source* is the same theorem but a different term,
and mixing them breaks `check` comparisons.  Therefore the GVN value tables are
**scoped to a script frame** (`Kernel::begin_frame` / `end_frame`): within one
script — one elaboration context — values are shared freely, but they never
cross a script boundary. Import results have the same restriction: a `Thm`
does not carry the sort constraints accumulated while deriving it.

## Historical measurements (v0.17.0, before replay isolation)

Corpus: 289 scripts (`library/` 123 modules + `examples/` 166 scripts),
261 834 trace steps.

```
per-process check            4497 ms   1.00x
per-process check --gvn      1198 ms   3.75x
one session                  1845 ms   2.44x
one session --gvn             480 ms   9.37x
```

One session with GVN therefore checks the whole repository in about a tenth of
the time of 289 separate released-checker runs, with identical output.  On
individual large files `--gvn` alone gives 3–4x:

```
mul_expand_four.zp          67.1 ms -> 18.8 ms   4418 steps
mul_eq_one_iff.zp          124.7 ms -> 38.1 ms   9036 steps
mul_order_reflect_pos_right 123.7 ms -> 42.5 ms  13534 steps
```

Ablation (per-process, from the prototype): derivation table alone 1.17x, gate
verdicts ≈ 0, subterm sorts 3.58x.  The subterm sort table is the lever; the
derivation table mostly buys the DAG accounting below.

## Value numbers are exposed

`--json` adds a dense `"vn"` to every step — two steps share a `vn` exactly when
they derived the same theorem — plus a `"gvn"` object with `lookups`, `hits`,
`hit_rate`, `gate_hits`, `sort_hits`, `distinct_values` and `redundant_steps`.
`--gvn --gvn-report` prints the most repeated values, which is the raw material
for the roadmap's proof-compression item (factor a repeated sub-derivation into
a lemma and import it).

## Sessions

`zeta_syntax::Session` owns one `Kernel` and one import cache:

```rust
let mut session = Session::with_gvn();
for (script, base) in scripts {
    let execution = session.check(&script, base)?;
}
```

Each script gets a fresh `AtomScope` and a parameter frame
(`Kernel::begin_frame` / `end_frame`), so one script's `a : Nat` can never be seen
by the next script’s `a`. `Session::cached_imports()` and the batch summary
count distinct parsed source texts, not theorem hits. `import/cached/` in a
trace means reuse within this root. Each new root re-reads all dependencies
and reconstructs their sorts, even when none of the source texts changed.

`zetaprover batch [--gvn] [--dump] FILE...` is the CLI form.  `--dump` emits
`path<TAB>steps<TAB>conclusion-rpn`, which `tools/verify_session.py` compares
against one-process checking for every script.

`python3 tools/replay_all.py --gvn -j 8` distributes roots across independent
batch processes. The default `-j 1` retains a single session per theory. With
more workers, up to four batches per worker are queued, with adjacent paths
spread across batches. Each batch must return exactly one row per root. Results
are gathered in input order. `--all-modes -j 4` also parallelizes standalone
checks; omit `-j` to test session isolation across the entire corpus at once.

## Historical verification (v0.17.0)

```
cargo test                        280 passed
tools/verify_session.py           289 scripts x 4 modes, 0 mismatches
tools/replay_all.py               289 scripts, 0 failed
tools/verify_pa_catalog.py        145 catalog entries replayed
python3 tools/build_pa_catalog.py 145 entries; only the toolchain hashes change
```

`docs/pa-library.md` and every catalogued statement are byte-identical to
PA-Core 1.0; the catalog diff is the checker source fingerprints plus the new
`gvn.rs` entry.

## What is still on the table

* **Probe rollback kills half the sort cache.**  `term_is_function` /
  `term_is_nat_predicate_body` must roll the sort state back, so every subterm
  sort entry they create is dropped again; the observed hit rate is ~50% where
  the raw repeat rate of `infer` calls is ~94%.  A read-only sort context
  (fork/merge instead of rollback) would fix it.
* **Nothing is cached across processes.**  A cross-run certificate or a trusted
  cache (`olean` style) is the next tier; it needs a proof-certificate format,
  an explicit adoption boundary for the resulting `Thm`, and a re-check mode.
* **Elaboration still depends on the sort state** (η-reduction).  Making
  `B M I → M` a pure function of the source would let value tables survive a
  script boundary and remove the one caveat above.
