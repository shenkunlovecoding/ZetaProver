# Trust model and soundness

M3 graph existence uses bounded ZF constructions. The function libraries do
not promote a functional relation to a kernel operator or invoke choice.

M2 set simplification is offline proof generation. Only the emitted ZF
derivations are checked. Neither the Python expression tree nor the generated
catalog is an axiom. General separation properties are conditional on the
membership equation; constructing a set still needs an admissible instance.

M1 logic modules are ordinary ZF proofs, not extra axiom schemas. Python source
generators and catalog tools have no theorem constructor. Each public step is
checked for empty hypotheses, and `classical` records `ax_lem` on that step's
dependency DAG, not permission to use it in its importing theory. None of
these modules requires choice.

M0 adds no trusted definitions, choice operator or search oracle. Qualified
aliases elaborate to terms. `witness` produces an open derivation; only the
ordinary deduction and existential elimination checks permit discharge.
`specialize` does not infer missing guards. Catalog matches are hints only.

This document describes what ZetaProver trusts, why the kernel rules are sound,
and what is explicitly **not** claimed by the v0.18.0 implementation.

## Trusted computing base

Trusted:

* [`crates/zeta-core/src/term.rs`](../crates/zeta-core/src/term.rs) — hash-consed
  term arena and identifier discipline.
* [`crates/zeta-core/src/kernel.rs`](../crates/zeta-core/src/kernel.rs) —
  opaque `Thm`, the inference rules and the axiom schemas.
* [`crates/zeta-core/src/sort.rs`](../crates/zeta-core/src/sort.rs) — sort
  reconstruction that gates every theorem-producing rule.
* [`crates/zeta-core/src/error.rs`](../crates/zeta-core/src/error.rs) —
  diagnostics only; it never constructs a theorem.
* The Rust standard library and compiler.

Not trusted:

* `crates/zeta-syntax` — term/λ parser, bracket abstraction, display, proof-script
  parser, derived macros and executor.
* `crates/zeta-cli` — argument handling, file I/O, text and JSON reports.
* `examples/`, tests and any user-supplied proof script.

The untrusted layers do call the kernel, but the kernel rechecks every step.  A
bug in the parser, bracket elaborator, macro normalizer or executor can make the
tool reject a valid proof or report a wrong message; it cannot make the kernel
accept an invalid theorem.  Bracket abstraction only builds terms, and
`unfold_pred` / `fold_pred` only emit primitive `ax_*` / `rewrite*` / `mp`
calls, so neither can bypass the sort gate.

`zeta-core` has no dependencies, no file or network I/O, no threads and no
`unsafe` code (`#![forbid(unsafe_code)]`).

## Why theorems cannot be forged

`Thm` is declared as

```rust
pub struct Thm {
    kernel: u64,
    prop: TermId,
    hyps: u32,   // index into the kernel's interned hypothesis-set table
}
```

with private fields, no public constructor and no `unsafe` in the crate.  The
only functions that construct a `Thm` are in `kernel.rs`; they are axiom
schemas, `assume` (which creates a derivation with one explicit hypothesis), or
rules that consume previously constructed derivations.  None of them creates a
closed theorem without an empty hypothesis set.

`hyps` indexes a kernel-owned table of canonical (sorted, deduplicated)
hypothesis sets.  Index `0` is the empty set.  A `Thm` therefore represents the
derivation `Γ ⊢ P`, not necessarily a closed theorem; `Thm::is_closed()` is
true exactly when `Γ = ∅`, and `Kernel::close` rejects an open derivation.  The
interned representation keeps `Thm` `Copy` while making it impossible to
separate a conclusion from its hypotheses.

Two additional guards:

* **Kernel id.** A theorem produced by one `Kernel` is rejected by any other
  kernel.  `Kernel` is not `Clone`.
* **Arena id.** `TermId` and `AtomId` carry the id of the arena that created
  them.  Passing an identifier to a different arena panics with a clear message
  instead of silently reinterpreting it.  (Kernel rules also compare term ids
  structurally through the hash-consed arena.)

These guards close the holes of the original Erlang prototype:

| prototype hole | v0.16.0 |
|----------------|---------|
| tags are forgeable — one can write `['⊦', garbage]` directly | `Thm` has private fields and no constructor outside the kernel |
| `verify(T, T)` trivially passes | there is no function-equality verifier and no way to supply a "proof function"; traces are replayed step by step through kernel rules |
| no whitelist of allowed rule calls | the Rust type system is the whitelist: only `zeta_core::kernel` can produce `Thm`, and it exposes only the checked rules |

## Intended reading of terms

The AST carries no type tags, as required by the spec.  Every proposition in a
theorem is nevertheless reconstructed against the **intended simply typed
reading** by [`crates/zeta-core/src/sort.rs`](../crates/zeta-core/src/sort.rs)
before the `Thm` is created:

* There is a domain of values containing a type of natural numbers, a type of
  sets (the individual domain of ZF/ZFC), and a type of propositions (two truth
  values).
* Every atom has a simply typed signature, e.g. `0 : Nat`,
  `succ : Nat → Nat`, `+ : Nat → Nat → Nat`, `natp : Nat → Prop`,
  `→ : Prop → Prop → Prop`, `∀ : (D → Prop) → Prop`,
  `∃ : (D → Prop) → Prop` (with `D = Nat` in PA and `D = Set` in ZF/ZFC),
  `∈ : Set → Set → Prop`, `≤ : Nat → Nat → Prop`, `< : Nat → Nat → Prop`.
* Application is curried typed application; an atom is also allowed to be a
  function argument only when its type permits it.
* `=` denotes identity (Leibniz equality); `→` is material implication.  `∀` /
  `∃` quantify over the kernel's individual domain: natural numbers in PA, sets
  in ZF/ZFC.  On propositions, `=` is truth-value equality, and `ax_iff_intro`
  assumes the corresponding extensionality.  `∈` is membership in ZF/ZFC
  (`x ∈ a` has the element `x` left and the container `a` right); in PA `∈`
  remains an ordinary parameter name.
* The combinators denote the usual functions on the appropriate function spaces.

Under this reading every axiom below is valid in the standard set-theoretic
model, and every rule preserves truth.

## Sort checking

The kernel is untyped but *sort-checked*.  `sort.rs` contains a first-order
unification checker over the signatures above.  Polymorphic constants (`=`,
`I`, `K`, `B`, `C`, `S`, `Φ`) are instantiated with fresh variables per occurrence;
every other atom is a parameter with one persistent sort per kernel instance.
A proposition is accepted only if it can be assigned sort `Prop`.

Consequences:

* `natp (natp 0)` and `succ (natp 0)` are rejected (`IllSorted`), because
  `natp` and `succ` expect a `Nat`;
* an equality must compare two terms of the same sort;
* one parameter cannot be used at two incompatible sorts in one kernel;
* `∀ p` requires `p : D → Prop` and `∃ p` has the same `(D → Prop) → Prop`
  signature, where `D = Nat` in PA and `D = Set` in ZF/ZFC;
* in set theories every arithmetic constant (`0`, `succ`, `+`, `*`, `natp`,
  `≤`, `<`, `-`) and the Nat-specific combinator `Φ` is rejected by the sort
  gate with an error naming the constant and theory; they remain reserved names
  and never fall through into free parameters;
* `≤` and `<` require two `Nat` arguments and produce a `Prop`.

The checker can only reject; it never rewrites, normalises or infers a
principal type.  Failed checks are transactional: the kernel rolls back the
substitution and the parameter-sort table, so a rejected theorem has no effect
on later checks.  It is part of the trusted core because letting an ill-sorted
instantiation through would defeat the intended-model reading of the axioms.
Untrusted parsing and display are not involved.

### Theories and the individual domain (v0.18.0, ZFC Z0)

A `Kernel` carries an immutable `Theory` chosen at construction:
`Theory::Pa` (the default for `Kernel::new`, `Default`, `Session::new` and the
old GVN entry), `Theory::Zf`, or `Theory::Zfc`.  A kernel never switches theory
and a frame only isolates parameters.  The theory selects the individual
domain of `∀`/`∃` (`Nat` for PA, `Set` for ZF/ZFC), enables `∈` as a built-in
constant with signature `Set → Set → Prop` in ZF/ZFC, and disables the PA-only
arithmetic vocabulary and `Φ` in set theories at the trusted sort gate.  In PA
`∈` is not reserved, so old PA scripts that used it as an ordinary parameter
keep their old meaning; no PA RPN or primitive step counts changed.

Quantifier rules explicitly constrain their eigenparameter or witness to the
current domain in the *same* sort transaction as the final proposition check:
`forall_intro`, `ex_elim`, `ax_forall_inst` and `ax_ex_intro`.  This matters for
constant predicates such as `K P`: even when the predicate body ignores the
variable, the generalized parameter or witness must be a `Nat` in PA and a `Set`
in ZF/ZFC.  Failure rolls back every binding, success commits the domain
constraint, and a GVN hit still validates the domain check, so a cached theorem
can never bypass it.  A disabled signature is rejected as ill-sorted rather
than becoming a free parameter.

The untrusted script layer reads a top-of-file `theory pa|zf|zfc` declaration
(default PA) and selects a kernel of the same theory; an explicit mismatch is
rejected before execution.  Imports obey the theory edge table
PA → PA, ZF → ZF, ZFC → ZF or ZFC, validated from each current source file's
declaration before the cache is consulted; cache keys include declared theory,
caller theory and effective classical permission.  Set-theory scripts allow
`ax_lem` by default (an explicit `classical` declaration is accepted but
redundant), while PA keeps its opt-in `classical` gate and import restriction.
The JSON report for set scripts adds `theory` and a stable, deduplicated
`used_axioms` list (a conservative dependency list, not a minimal axiom set).

Z0 adds **no set-specific axioms**.  It proves only common-logic theorems over
the Set domain (for example `∀x ∃y (y = x)`), and ZF/ZFC remain incomplete until
extensionality, empty set, pairing and the later milestones are implemented;
all set-specific axioms remain future trusted work reviewed under this model.

### Set-theory axioms (v0.19.0, ZFC Z1)

Three fixed-template set axioms are added to the trusted kernel, available only
in ZF/ZFC:

* `ax_ext(a,b)` proves `(∀x (x ∈ a = x ∈ b)) → a = b`.  Here `x ∈ a = x ∈ b`
  is proposition equality (`↔` at the surface), so the antecedent is the
  definitional extensionality formula.  If two sets have the same members they
  are equal in the intended set-theoretic model.
* `ax_empty()` proves `∃e ∀x (x ∈ e → False)`: the empty set exists.
* `ax_pair(a,b)` proves `∃p ∀x (x ∈ p = (x = a ∨ x = b))`: the unordered pair
  exists.

Each constructor accepts only the table parameters (`a,b` or none) and builds
the conclusion from a fixed I/K/B/C/S combinator template; callers never supply
a formula or conclusion.  The templates are structurally identical to the
untrusted bracket abstraction of the natural lambda abbreviations in set mode
(`λe. ∀x (x ∈ e → False)`, `λa.λb.∀x (x ∈ a = x ∈ b)`, and
`λa.λb.λp.∀x (x ∈ p = (x = a ∨ x = b))`) and contain no `Φ`.  The kernel tests
unfold the templates at fresh atoms with the combinator axioms, checking the
membership orientation (`x ∈ a`), parameter order (swapping `a,b` swaps sides
or disjuncts), quantifier scope and sort rollback on failure.  Because `∈` is
an ordinary parameter in PA, the three constructors explicitly reject PA with
`IllSorted` before sort inference; in ZF/ZFC the sort gate requires `Set`
arguments.  These axioms are standard ZF axioms and add no rule beyond the
intended set model.

`library/set/` builds the first checked consequences from those three axioms
(`or_idem`, empty uniqueness and existence-uniqueness, pair uniqueness,
singleton existence/uniqueness, subset antisymmetry), and `examples/set/`
clients use them through imports.  Z1 still lacks separation, replacement,
union, power set, infinity, foundation and choice; full ZF/ZFC is not claimed.


### Mode-checked set axioms (v0.20.0, ZFC Z2)

Z2 adds the standard separation and replacement schemas, restricted to
first-order definable formulas/relations by a trusted mode checker:

```text
ax_sep(a, P)   ⊢ ∃b ∀x (x ∈ b ↔ (x ∈ a ∧ P(x)))
ax_repl(a, R)  ⊢ (∀x (x ∈ a → ∃!y R(x,y))) →
                   ∃b ∀y (y ∈ b ↔ ∃x (x ∈ a ∧ R(x,y)))
```

`∃!y R(x,y)` is the usual expansion `∃y (R(x,y) ∧ ∀z (R(x,z) → z=y))`.
The premise of replacement is part of the conclusion; without a proof of
single-valuedness on `a`, only the conditional proposition is available.

**Mode checker contract (trusted).**  Both axioms call `require_set_theory`
before any sort inference.  All of the following run in one sort transaction:

1. Validate `a : Set`, `P : Set → Prop` (separation) or `R : Set → Set → Prop`
   (replacement), and infer every non-built-in atom occurring anywhere in the
   original terms.  Every such free parameter must resolve to exactly `Set`:
   unresolved types, `Prop`, opaque predicates and function parameters are
   rejected even if they occur only inside a `K`-erased argument (`mode.rs`
   performs the original-term pre-scan before reduction).  On any failure all
   sort/param bindings roll back and no `Thm` exists.
2. Apply `P` to one and `R` to two freshly minted internal atoms (atom identity,
   not display name); each `∀`/`∃` predicate encountered is likewise applied to
   a fresh internal atom and checked with that variable in scope.  Fresh
   identities prevent capture and make repeated user variable names irrelevant.
   No lambda/binder AST, mutable context or proof-state is introduced.
3. Head reduction uses only the existing saturated `I`/`K`/`B`/`C`/`S` equations,
   preserving extra arguments (`I x rest → x rest`, `K x y rest → x rest`,
   `B f g x rest → f (g x) rest`, `C f x y rest → f y x rest`,
   `S f g x rest → f x (g x) rest`).  It is repeated at the root until no
   redex remains; frontend normalization/pretty-printing/caller certificates
   are never trusted.  Each equation is semantically valid at every simply
   typed instantiation of the combinators.
4. The resulting formula is checked structurally: set terms reduce to a
   verified external set parameter or a current internal variable; formulas
   are `False`, membership of two set terms, equality where *both* sides are
   set terms or *both* sides are verified formulas (proposition equality treated
   as equivalence), implication/conjunction/disjunction of two formulas, and
   `∀`/`∃` over a predicate checked at a fresh set variable.  Any other atom,
   head, arity, residual function, opaque predicate, free proposition,
   function equality, mixed equality or undecided equality type is rejected.
   This is precisely a first-order set-theory formula with set parameters.
5. The checker uses an explicit work stack, a node budget (`10_000`) and a
   reduction-step budget (`10_000`).  Exhaustion returns the dedicated
   `ErrorKind::ModeBudgetExceeded`; whitelist/shape failures return
   `ErrorKind::NotFirstOrder`.  There is no partial result, no cross-call
   cache, and sort state is restored on failure.  GVN is consulted only after
   the complete validation succeeds, so a failed mode check can never return a
   cached theorem.
6. The conclusion is assembled from fixed I/K/B/C/S templates applied to the
   *original* `a` and `P`/`R` (reduction is only for checking and never changes
   the final RPN).  Temporary internal variables cannot appear in the result;
   external set parameters occurring in the formula, including `a` itself,
   are preserved.  The fixed templates are the set-mode bracket abstractions of
   the displayed schemas and contain no `Φ` or caller-supplied formula.

The soundness argument is therefore line-by-line: the head reductions preserve
intended semantics by the combinator equations; the whitelist is a structural
recursion over exactly the first-order formula grammar, so accepted
predicates/relations are first-order definable in the language of set theory;
fresh atom identities make the quantifier/application instances capture-free;
and the templates are exactly the separation/replacement schema instances with
the checked terms.  Separation then gives the intersection `{x∈a : x∈b}`, and
replacement applied to the first-order-definable relation `R(x,y) = Pair(x,x,y)`
(whose single-valuedness is proved from Z1 pairing/extensionality) yields the
singleton image set.  `library/set/intersection.zp`, `russell.zp`,
`pair_exists_unique.zp` and `replacement_singleton.zp` exercise these paths.

**Eta bridge note.**  The kernel has no eta rule.  The untrusted scripts that
prove the replacement image bridge the generalized premise to the fixed
template's beta-normal predicate terms by explicit proof steps (normalized
terms and quantifier introduction/elimination); this changes no kernel rule.
The fixed template's normalized predicate terms are intentionally enumerated in
that proof module and are candidates for a future untrusted author helper.


### Remaining ZF axioms (v0.21.0, ZFC Z3)

Z3 adds the four remaining standard ZF axioms as fixed I/K/B/C/S-only templates
(no `Φ`, no lambda/binder AST, no caller-supplied formula):

```text
ax_union(a)       ⊢ ∃u ∀x (x∈u ↔ ∃y (y∈a ∧ x∈y))
ax_power(a)       ⊢ ∃p ∀x (x∈p ↔ ∀t (t∈x → t∈a))
ax_infinity()     ⊢ ∃i Ind(i)
ax_foundation(a)  ⊢ (∃x (x∈a)) → ∃x (x∈a ∧ ¬∃y (y∈x ∧ y∈a))
```

where `Ind(i)` is the conjunction of (`∃e (Empty(e) ∧ e∈i)` with `Empty` exactly
the Z1 predicate `∀z (z∈e → False)`) and closure under successor:
`∀x (x∈i → ∃s (s∈i ∧ Succ(x,s)))` with
`Succ(x,s) := ∀t (t∈s ↔ (t∈x ∨ t=x))`.  Subset in the power-set axiom is the
expanded pointwise formula `∀t (t∈x → t∈a)`; membership in the union is
`∃y (y∈a ∧ x∈y)`.  All four constructors call `require_set_theory` before
sort inference (PA rejects them), accept only the displayed Set parameters,
and let the existing sort gate check Set arguments with rollback on failure;
the original `a` is retained in the conclusion.

These are the standard ZF union, power-set, infinity and foundation/regularity
axioms.  Foundation is stated relationally only for nonempty sets and yields an
`∈`-minimal element; applied to the singleton `{x}` it gives `x∉x`.  Infinity
introduces only a relation-style inductive set (no PA `0`/`succ`/`nat_ind` and
no choice/global functions).  The `library/set/` proofs construct the usual ω
as the separation subset of an inductive set consisting of elements belonging
to every inductive set, prove it inductive, minimal and unique, and use
separation again to derive the induction principle for definable membership
properties.  Z3 therefore completes the ZF axiom list; ZFC remains incomplete
until Z4 adds `ax_choice`.


### Choice (v0.22.0, ZFC Z4)

Z4 adds one ZFC-only axiom with a fixed I/K/B/C/S template (no `Φ`, no
caller-supplied formula and no global choice/select symbol):

```text
ax_choice(f) ⊢ (NonEmpty(f) ∧ Disjoint(f)) →
                  ∃c ∀a (a∈f → ∃!x (x∈a ∧ x∈c))
```

with `NonEmpty(f) := ∀a (a∈f → ∃x (x∈a))` and `Disjoint(f) := ∀a (a∈f →
∀b (b∈f → (a=b ∨ ¬∃x (x∈a ∧ x∈b))))`.  `ax_choice` calls a kernel guard
that permits only `Theory::Zfc`: both PA and ZF direct Rust calls fail with
`IllSorted` before sort inference (and the script rule table advertises it only
for ZFC).  In ZFC the sort gate checks `f : Set` and rolls back on failure; the
original `f` is retained in both the premise and conclusion.  The conclusion
is conditional: the selector existence is not asserted without the nonempty
and pairwise-disjoint premises.  The selector `c` is not required to contain no
extra elements; a proof may restrict it to the union of `f` by separation.

The ZF library proves Kuratowski ordered-pair existence/injectivity, Cartesian
product existence via power set plus separation, relation/function/domain/range/
surjection definitions, and Cantor's diagonal theorem that no surjection from
`A` onto its power set exists using only ZF.  The ZFC side applies `ax_choice`
to tagged pairwise-disjoint fibers of a set-indexed nonempty family and
recovers a choice function; it also covers the empty-index and duplicate-fiber
cases.  ZFC scripts may import the ZF Cantor proof (the import edge table allows
ZFC→ZF); ZF scripts cannot import ZFC-only choice proofs or call `ax_choice`.
This establishes the ZF/ZFC rule split; it does not claim a proof of AC
independence.


### Set catalog and release evidence (v0.23.0, ZFC Z5)

`library/set/catalog.json` and the generated `docs/set-library.md` are
untrusted derived artifacts: `tools/build_set_catalog.py` replays each of the
23 `library/set` sources and records its theory (`zf`/`zfc`), every public
closed export with canonical RPN, conservative primitive axiom footprint, exact
DAG footprint, source/dependency digests and independent clients.  The catalog
also records all ten fixed set axioms (`ax_ext`, `ax_empty`, `ax_pair`, `ax_sep`,
`ax_repl`, `ax_union`, `ax_power`, `ax_infinity`, `ax_foundation`, `ax_choice`)
with their theories, stages and positive/negative evidence references.
`tools/verify_set_catalog.py` independently rechecks the 39 catalog entries
(23 sources), module/export coverage, client closure, evidence files/tests, and
the checker fingerprint; the PA catalog scopes and their catalogs are unchanged.
No trusted kernel rule is added by the catalog tooling.

### Value numbering (v0.17.0)

`Kernel::enable_gvn()` adds an opt-in derivation store keyed by value number.
A value number is `(prop, hyps)`: both are interned, so the pair identifies a
theorem exactly.  On a hit the kernel returns a `Thm` that a rule already
produced **in this run**; no new way of building a theorem is introduced, and
the kernel still has exactly one constructor (rule application).  Only
successful gate verdicts and *ground* sorts are memoized, and a rolled-back sort
transaction also drops the sorts it memoized.

Derivation lookup follows validation. The gate may reuse a live ground `Prop`
sort, never an independent verdict or the existence of a theorem. Explicit
domain and mode checks still run. Free sort variables in errors are numbered
locally so cache-dependent allocation counts do not affect diagnostics.

A **session** (`zeta_syntax::Session`, `zetaprover batch`) shares a kernel and
parsed imports keyed by exact source text. A cached theorem alone cannot
restore the type constraints of a replay. Checked imports and GVN values
therefore never cross root checks, even on failure. Each new root reads
its dependencies again. A parameter frame is an outer sort transaction:
inner commits preserve the undo log until the frame rolls back, including
bindings of variables allocated before it opened. `tools/verify_session.py`
compares session conclusions and trace sizes with isolated checks.

## Falsity and negation

`False` is a reserved constant of sort `Prop`, interpreted as false. It cannot
be generalized as an eigenparameter or used at sort `Nat` or as a function.
`ax_false_elim(P)` constructs the sort-checked closed schema `False → P`, valid
because its antecedent is false. It does not construct a theorem of `False`.

Surface `(P ¬)` elaborates to `(P False →)`; bare `¬` elaborates to `(→ False C)`.
The latter function application can be unfolded by `ax_C`. No negation
constructor or reduction is added to the kernel. `mp` derives False from P and
its negation, unioning both hypothesis sets; `deduct` discharges an assumption
from a contradiction to prove its negation. Ex falso also uses ordinary `mp`
and preserves every open hypothesis. `close` still rejects an open contradiction.

## Rule-by-rule justification

### `mp(⊢ P, ⊢ P → Q) = ⊢ Q`

Modus ponens.  The kernel requires the second proposition to be syntactically
`(→ P Q)` with the *same* `P` term id as the first theorem.  If both premises are
true in the model, `Q` is true.

### `congr(⊢ a = b, x) = ⊢ a x = b x`

Application congruence.  If `a` and `b` denote the same value, applying both to
the same argument yields equal values.  The rule is needed for flat spines:
`I f x` has no subterm `I f`, so `ax_I(f)` plus `rewrite_at` cannot reach it;
`congr` turns `I f = f` into `I f x = f x`.  The conclusion is sort-checked, so
applying a non-function is rejected.

### `rewrite(⊢ a = b, ⊢ φ[a]) = ⊢ φ[b]`

and `rewrite_at` with an explicit path.  If `a` and `b` denote the same value,
replacing an occurrence of `a` by `b` in a proposition does not change its truth
value.  The kernel

1. checks that the equation's proposition is `(a b =)`,
2. selects one occurrence (the first in root-first, left-to-right order, or the occurrence at
   the given application path),
3. rebuilds the proposition with `b` in that position.

This is the standard Leibniz substitution principle.  It is a *substitution* of a
proved equation, not definitional equality: no term is reduced, normalised or
unified.  Operator heads are atomic in the term representation and are not
addressable occurrences, which can only make rewriting incomplete, never
unsound.

### Equality axioms

* `a = a` (reflexivity)
* `(a = b) → (b = a)` (symmetry)
* `(a = b) → ((b = c) → (a = c))` (transitivity)

These are the usual laws of identity.

### Equivalence eliminations

* `(p = q) → (p → q)`
* `(p = q) → (q → p)`

Read on propositions, equality of truth values implies both implications.

### Equivalence introduction

`(p → q) → (q → p) → (p = q)` is propositional extensionality.  In the intended
model propositions are truth values, so two propositions with the same truth
value are equal; both implications force exactly that.  This is an additional
axiom, not a derivable theorem: the two elimination directions alone do not
imply it.  It is consistent with the existing equality axioms and with
`False`/`→`, and it makes `=` on propositions a complete equivalence.
The `iff_intro` macro is untrusted elaboration of this axiom plus two `mp`
steps; it cannot construct a theorem directly.

### Order relations

`≤` and `<` are primitive `Nat → Nat → Prop` constants with these axioms:

```text
x ≤ x
0 ≤ x
x ≤ succ x
x ≤ y → y ≤ z → x ≤ z
x ≤ y → y ≤ x → x = y
x ≤ y → succ x ≤ succ y
succ x ≤ succ y → x ≤ y
x < y → succ x ≤ y
succ x ≤ y → x < y
x < 0 → False
```

They hold in the standard natural numbers with the usual order, so they add no
inconsistency.  The two `<`/`≤` bridge axioms define `<` completely relative to
`≤`; the remaining axioms are the standard Peano order facts.  `≥` and `>` are
**not** kernel constants: the untrusted parser elaborates `(a b ≥)` to
`(b a ≤)` and `(a b >)` to `(b a <)`, and the display layer only ever sees
`≤` / `<`.  A bug in this sugar can only produce a different (or rejected)
term, never a theorem the kernel did not check.

### Combinator axioms

```text
I x       = x
K x y     = x
B f g x   = f (g x)
C f x y   = f y x
S f g x   = f x (g x)
Φ f g h x = f (g x) (h x)
```

These are the defining equations of the combinatory algebra used for point-free
abstraction.  They are valid in any model containing the corresponding functions.
No fixed-point combinator is included, and the logic has no comprehension
principle, so the usual Curry-paradox path is not available.

### Arithmetic axioms

* `natp 0` — zero is a natural.
* `∀x. natp x → natp (succ x)` — the naturals are closed under successor.
* `natp x → natp y → natp (x + y)` — the naturals are closed under addition.
* `∀x. natp x → x + 0 = x` — right identity of addition on naturals.  This is
  the base equation of the recursive definition; it is taken as an axiom in the
  current fragment.
* `natp x → natp y → x + succ y = succ (x + y)` — the successor recursion
  equation of addition.  With the right-zero axiom this is the usual recursive
  definition of `+` on its second argument.
* `x * 0 = 0` — the zero recursion equation of multiplication.  It is
  unguarded: the equation holds for every term of the fixed signature, exactly
  like `a - 0 = a`, so a proof may rewrite `t * 0` before knowing `natp t`.
* `natp x → natp y → x * succ y = x + x * y` — the successor recursion equation
  of multiplication, guarded on both arguments like `ax_plus_succ`.  Its
  right-hand side stays inside `Nat` through the addition closure axiom, which
  is what makes an induction on the second factor go through.
* `natp x → natp y → natp (x * y)` — the naturals are closed under
  multiplication.
* Induction schema, instantiated at an explicit predicate term `p`:
  `p 0 → (∀x. natp x → (p x → p (succ x))) → (∀x. natp x → p x)`.

The induction schema is valid for every well-typed predicate `p : Nat → Prop`.
Unlike the spec's sketch, `p` is a schema parameter rather than a point-free
quantification over predicates; the resulting instances are the same.

Multiplication is the standard Peano recursion pair on its second argument, so
the intended reading on `Nat` is the usual product; nothing about it can produce
`False` that the addition axioms could not.  `x * 0 = 0` is the base equation of
that reading and the successor equation is its step.  Checked instances:
`a * 1 = a` (`mul_one.zp`), `a * 2 = a + a` (`mul_two.zp`, reusing the first
lemma through the library import) and `0 * a = 0` by induction (`zero_mul.zp`).

The left-zero rules used by M3 are derived, not separately assumed:

```text
0 + 0 = 0                     ax_plus_0 at 0, then mp with natp 0
0 + succ y = succ (0 + y)     ax_plus_succ(0, y), then mp with natp 0 and natp y
```

The M3 proof then uses induction to conclude `∀n. natp n → 0 + n = n`.

### Universal instantiation

`(∀p) → (p x)` for a predicate term `p` and a term `x`.  If `p` holds for every
value of the theory's individual domain, it holds at `x`; the kernel explicitly
requires `x` to have that domain sort even when `p` ignores `x`.

### Universal generalization

```text
∀-intro:  Γ ⊢ p x  ⟹  Γ ⊢ ∀p     provided x is a parameter,
                                  x does not occur in p,
                                  x does not occur in Γ,
                                  and p : D → Prop (D = Nat in PA, Set in ZF/ZFC), with x explicitly constrained to D
```

`x` is a schematic placeholder ("an admissible arbitrary domain element"), not a
constant.  If the derivation establishes `p` at such a placeholder and neither
`p` nor any open hypothesis mentions it, then the proof works for every value,
which is exactly `∀p`.  Binding a reserved constant (`0`, `succ`, …) is rejected
so that `natp 0` cannot be turned into `∀n. natp n`; a predicate or hypothesis
mentioning `x` is rejected because it would capture the placeholder.  The full
argument is in [design.md](design.md).

### Existential introduction and elimination

`ax_ex_intro(p, x)` proves `p x → ∃p`; any well-sorted term `x` of the current
individual domain is a witness (the domain is checked explicitly).

```text
∃-intro:  Γ ⊢ p x        ⟹  Γ ⊢ ∃p
∃-elim:   Γ₁ ⊢ ∃p,  Γ₂ ⊢ p x → q
          ⟹  Γ₁ ∪ Γ₂ ⊢ q   provided x is a parameter,
                                x does not occur in p,
                                x does not occur in q,
                                and x does not occur in Γ₁ ∪ Γ₂
```

`ex_elim` is the dual of `forall_intro`.  In the intended model, `∃p` gives a
witness `w` with `p w`.  The second premise is a schematic derivation of
`p x → q` at a parameter `x`; because `x` occurs in neither `p`, `q` nor the
open hypotheses, the derivation can be instantiated at `w`, and modus ponens
yields `q`.  The `x ∉ p` condition prevents capture in the predicate, `x ∉ q`
keeps the conclusion independent of the witness, and the hypothesis check keeps
an open derivation from smuggling a fact about one placeholder into the result.
The rule is primitive because the combinator-encoded predicate has no kernel
normalizer with which to build the quantified `∀` premise; keeping it primitive
also means the same `ensure_absent_from_term` / `ensure_absent_from_hyps`
helpers are shared with `forall_intro`.

### Equivalence introduction and order

These are described with the other equivalence and order axioms above.  The
macro `iff_intro` is untrusted; `≤` / `<` are trusted axioms; `≥`, `>` and `↔`
are untrusted surface/display sugar only.

### Truncated subtraction, conjunction and disjunction

`- : Nat → Nat → Nat` is defined by three recursion equations:

```text
a - 0 = a
0 - b = 0
succ a - succ b = a - b
```

These are the standard monus recursion on unary naturals, so they are valid in
the intended model.  `ax_natp_sub`, `ax_natp_succ_inv` and
`ax_natp_plus_inv` add the Nat closure/predecessor/summand facts needed by the
library proofs.  They do not construct `False`; every conclusion is a
sort-checked equation or implication.

`∧ : Prop → Prop → Prop` is a constructive primitive with introduction and
left/right elimination schemas:

```text
p → q → (p ∧ q)
(p ∧ q) → p
(p ∧ q) → q
```

The schemas are sort-checked logic rules, not arithmetic axioms. They are used
by guarded existential witnesses such as `∃x.(natp x ∧ P(x))`; the kernel still
only quantifies over Nat predicates, so this is an ordinary existential whose
predicate contains a Prop conjunction. The implementation is tested for shape,
closure, ill-sorted rejection and sort-transaction rollback.

`∨ : Prop → Prop → Prop` has the standard introduction and elimination
schemas; `p ∨ q` is true exactly when one disjunct is.  The elimination schema
is the usual case analysis: from `p ∨ q`, `p → r` and `q → r`, conclude `r`.

`ax_imp_1(p, q) : p → (q → p)` is Hilbert A1.  The primitive `deduct` rule can
only discharge a hypothesis already present in `Γ`; A1 supplies the vacuous
implication used by induction and case-split branches.  The `weaken(@thm, P)`
macro is untrusted elaboration of `ax_imp_1` plus `mp`.

`congr_fun(@a_eq_b, f) : f a = f b` is the standard congruence of equality
under a fixed function, complementary to `congr` (which applies the equation
itself as a function).  Both are sound Leibniz replacement principles.

The four `ax_le_plus*` axioms are the standard addition monotonicity and
cancellation facts for the natural order.

### Assumptions and deduction

```text
assume(P)          {P} ⊢ P
deduct(Γ ⊢ P, H)   Γ \ {H} ⊢ H → P        provided H ∈ Γ
close(Γ ⊢ P)       ⊢ P                    provided Γ = ∅
```

`assume` first sort-checks `P`, then creates a derivation whose only hypothesis
is `P`.  Every other rule unions the hypothesis sets of its premises, so a step
that depends on an assumption remains open even when its conclusion is a
different proposition.  `deduct` is the semantic deduction theorem: if `P` is
derivable from `Γ ∪ {H}`, then `H → P` is derivable from `Γ`.  It removes
exactly the named hypothesis and wraps the conclusion in an implication of the
same formula.  `close` is the only gate to a closed theorem; it rejects any
non-empty `Γ`.

This is where the implementation deliberately keeps `Thm` as an explicit
derivation node instead of expanding every `deduct` into `ax_imp_1` /
`ax_imp_2` plus a syntactic induction.  Both presentations yield the same
closed theorems; the hypothesis-set presentation keeps the trace flat and makes
the dependency on assumptions machine-visible.  The script executor applies the
same closure condition to the final step, so a `.zp` proof cannot report an
open derivation as a theorem.

### Nat closure for addition

`ax_natp_plus` is a trusted arithmetic schema checked by the same sort gate as
all kernel axioms. It introduces no theorem of `False`; it only supplies the
inductive Nat closure fact needed to instantiate existing arithmetic schemas at
compound sums. The resulting compound-plus-zero example remains a replayed
primitive proof, not a trusted shortcut.

### Peano successor separation

The kernel constructors `ax_succ_ne_zero` and `ax_succ_injective` build only
sort-checked implications. Their equality terms are ordinary arena terms and
all parameter sort constraints roll back when construction fails. The schemas
add no inference power outside the declared Peano model and cannot construct a
proof of `False` directly.

### False elimination macro

`exfalso` is untrusted elaboration only: it creates `ax_false_elim(P)` and
passes the checked False theorem through `mp`. It cannot create False or bypass
the sort gate.

### Deduction composition macro

The executor macro `deduct_mp` emits two ordinary kernel calls, `mp` and
`deduct`, and returns the latter. It cannot construct a theorem directly; the
same hypothesis union and exact discharge checks apply.

### Derived associativity and two-hypothesis deduction

Addition associativity is proved from the existing arithmetic schemas,
`ax_nat_ind`, equality rules and generalization. It is not a new axiom.
The induction wrapper retains `natp(a)` and `natp(b)` until their explicit
discharge. Generalizing b is permitted because b occurs in neither the
abstracted predicate nor the remaining hypothesis `natp(a)`; generalizing a
occurs after closure. Imported compound-term specialization uses ordinary
`ax_forall_inst` and `mp`, with normalization justified by primitive equalities.

`deduct2` is untrusted elaboration of two `deduct` calls. It inherits their exact
hypothesis-membership checks and cannot silently remove additional assumptions.

### Classical axiom

`ax_lem(p) : p ∨ ¬p` is the only axiom that goes beyond constructive reasoning.
Under the truth-value reading of `Prop` used throughout this document it is a
tautology: every proposition is either true or false.  It cannot produce `False`
by itself, and it does not interact with the term-level combinators (`I` through
`Φ` are uninterpreted equations, and there is no fixed-point combinator), so the
usual Curry-paradox route stays closed.  DNE (`¬¬p → p`) is a derived theorem of
that axiom (`examples/classical_dne.zp`, 14 steps), so no second classical
schema is needed.

The `classical` declaration is enforced by the untrusted executor, which also
propagates classicality through imports and through the per-run import cache.
In ZF/ZFC scripts classical logic is allowed by default (an explicit `classical`
declaration is accepted but redundant); PA keeps the opt-in gate.  The kernel
still sort-checks every `ax_lem` instance in every theory.  A
bug in that policy can only make a classical derivation *look* constructive; it
cannot make a constructively unprovable theorem appear, because the kernel still
checks every `ax_lem` instance against the trusted axiom.  The reverse claim -
"this derivation needs no classical axiom" - is witnessed by the absence of
`ax_lem` in the primitive trace.

`iff_intro` is untrusted elaboration of `ax_iff_intro` plus two `mp` calls. It
recovers the propositions from the forward premise and cannot construct a
theorem directly. The axiom itself is trusted and assumed consistent with the
truth-value reading of `Prop`.  The order axioms are ordinary sort-checked
implications/equalities over the primitive `≤` / `<` constants; they are
standard Peano facts and cannot construct `False` without an additional
refutable premise.  `ex_elim` is a kernel rule, not a macro: the freshness
checks run before `make_with`, so a failed attempt cannot return a theorem.

### Checked lemma imports

`import NAME = "path.zp"` is an executor convenience, not a trusted rule. The
executor parses the referenced source and invokes the same primitive executor
with the same `Kernel`; therefore sort checks, kernel ownership, hypothesis
union and final closure are replayed. Only a closed imported `Thm` is inserted
as `@NAME`; every other export (`@NAME::step`, `$NAME::term`, `$NAME::param`) is
a value the file itself produced, never a fabricated one. Imported trace entries
are retained with an `import/` prefix, so omission or substitution cannot hide a
proof step from JSON/verbose audit output. Relative nested paths and a 32-level
cap are parser / executor resource policy, not logical assumptions. No `Thm`
fields cross a file boundary.

Three elaborator features surround that replay, and none of them adds a kernel
rule:

* **Namespaced exports.** `@NAME::step` is a lookup in the executor's theorem
  environment. An open step keeps its hypothesis set, so a caller can only use
  it through ordinary `deduct`; the kernel still enforces closure at the end of
  the importing script.
* **Private parameters.** A free atom of an imported file is interned through
  `Kernel::scoped_atom`, which creates an **unregistered** atom with a distinct
  `AtomId` (displayed `param@NAME`). It is an ordinary parameter as far as the
  sort gate is concerned: it gets its own persistent sort variable, exactly like
  any other unbound atom. The change removes a composition hazard, not a proof
  obligation - previously the shared parameter table let loading a lemma
  constrain the sorts the caller could use for the same spelling, so the
  well-sortedness of a script depended on import order.
* **Import-time substitution.** `(param := term)` replays the file with the
  caller's term in place of the parameter. Every rule is re-run, so the instance
  is checked from the axioms; this is schematic instantiation of an already
  checked derivation, not a new inference step. A binding that matches no free
  parameter is rejected, and reserved constants cannot be bound.

The per-run import cache stores `Thm` values that this kernel produced earlier in
the same root frame, keyed by resolved parent directory, file name, exact
source, substitutions and permissions. It never deserializes a theorem or skips a rule for
an instance it has not already checked, so a cache hit cannot introduce an
unchecked derivation. Cache hits stay visible as `import/cached/` trace entries.

`zetaprover inline` is untrusted source-to-source tooling: it recursively
replaces imports with the imported proof code, applies parameter substitutions,
renames private atoms/steps/terms to collision-free names, materializes beta
normalization evidence, and checks each module for closure and target agreement
before omitting its local `check` (the root `check` is kept). It executes the proof,
but the produced file carries no trust: it is a plain `.zp` script whose every
step and final closure are rechecked by the ordinary checker. Renaming fresh
atoms can change display names relative to the original scoped atoms; the
underlying theorem is preserved up to that renaming.

### Polymorphic S

`S : (A → B → C) → (A → B) → A → C` denotes the function
`S f g x = f x (g x)`. The schema `ax_S(f,g,x)` is equality of those values,
valid in the same simply typed function model as B and C, including Nat,
Prop and function results. Its constructor calls the existing sort gate and
rolls back parameter bindings on failure. S is reserved and cannot be an
eigenparameter. No theorem constructor or hypothesis manipulation is added.

### Bracket abstraction and predicate macros (untrusted)

`term_text.rs` accepts `λx. body` and `bracket.rs` compiles it to
`I/K/B/C/S/Φ`.  This is *term construction only*: it never creates a `Thm`.  The
resulting term still has to pass the kernel's sort gate when it is used in a
theorem.  Bound variables are renamed with `Kernel::fresh_atom`, which creates
an **unregistered** atom: `atom(name)` later creates a different `AtomId`, so a
free atom with the same textual name cannot be captured.  The elaborator also
rejects a result that still contains the bound atom. `Kernel::atom_term`
recovers the original atom identity when rebuilding an application head, so
unregistered binders are never replaced by registered same-named free atoms.

η-reduction `B M I = M` is guarded by `Kernel::term_is_function`, a read-only
sort query that always rolls its bindings back.  Without the guard, an
ill-typed `λx. 0 x` would silently become the constant `0` and the later sort
gate would see a different, valid proposition.

The compact Φ optimization uses a read-only body/parameter query: inference
must establish Prop/Nat respectively, otherwise abstraction uses general S.
Both query outcomes restore sort bindings; the query constructs no theorem.

`unfold_pred` / `fold_pred` are proof-producing normalizers.  They reduce
combinator prefixes with the corresponding `ax_*` equations, use `congr` to
carry extra spine arguments (`I f x = f x`), and rewrite at explicit paths.
Every emitted step is a primitive kernel call, so a bug can only produce a
different (or rejected) proof, not an unsound theorem.

The point-free and existential helpers are the same kind of elaboration. `inst`
reads the predicate out of a theorem's `∀` conclusion; `generalize` runs bracket
abstraction to build `p`; `generalize_as(p,x,@p_x)` uses an explicit family when
inference is too large; `exists_intro`, `assume_exists`, `unfold_exists`,
`deduct_hyp`, and `ex_elim_infer` reuse exact checked predicates and hypotheses.
They expand only to primitive kernel calls and never construct a `Thm` directly.
The `check` comparator is also untrusted: after an exact comparison fails it may
open corresponding nested quantifiers and compare local combinator normal forms,
but it requires equal free-parameter identities. It only decides whether to
accept the user's assertion; the kernel has already checked the theorem that is
reported.

## What is assumed

1. **Consistency of the axioms** in the intended model.  This is a standard
   mathematical fact for the above axioms — including the Peano order axioms
   and propositional extensionality (`ax_iff_intro`) read as truth-value
   equality on a two-element `Prop`; it is not machine-checked here.
2. **The declared signatures are the intended ones.**  The kernel enforces
   well-sortedness against `sort.rs`; it assumes those signatures (and the
   intended simply typed reading of the combinators) are the right model.
3. **No `unsafe` in clients.**  In-crate `unsafe` is forbidden; a client using
   `unsafe` to transmute a value into a `Thm` is outside Rust's safety model and
   outside this trust argument.
4. **Hash-consing correctness.**  `Node` equality and hashing are structural, so
   within an arena equal ids mean equal trees and different ids mean different
   trees.

## What is not claimed

* A proof of consistency.  We do not prove the axiom set consistent here;
  Gödel's incompleteness theorems would apply to any sufficiently strong
  extension. Falsity and negation enable object-level contradiction proofs,
  but are not an internal encoding of proofs or a consistency theorem.
* Completeness or decidability.
* General type soundness beyond the fixed signature environment; the sort checker is not a type theory.
* Correctness of the parser, display layer, CLI, JSON output or example scripts.
* Import/export bridges to Lean, Coq, Isabelle or Metamath.
* Resource bounds: a huge script can consume memory and time.  The parser has a
  nesting-depth limit (2048), but there is no overall proof-size limit.

## Known limitations

* **Sort reconstruction, not a type theory.**  The checker enforces the fixed
  signature environment above.  It is not a dependent type checker, has no
  user-declared types and no polymorphism beyond the built-in combinator
  schemas.
* **Propositional extensionality is an axiom.**  `ax_iff_intro` is the only
  introduction direction for `=` on propositions.  It is assumed, not derived;
  the consistency argument is the truth-value reading of `Prop`.
* **Quantifier domain is fixed by the theory.**  `∀` and `∃` have signature
  `(D → Prop) → Prop` with `D = Nat` in PA and `D = Set` in ZF/ZFC.  There is no
  quantification over `Prop`, over function spaces or over multiple sorts in one
  kernel.  ZF implements Z0–Z3 (all ZF axioms: domain switching, membership,
  extensionality, empty set, pairing, mode-checked separation/replacement,
  union, power set, infinity and foundation).  ZFC additionally implements
  `ax_choice` (Z4), with the ZF/ZFC rule and import split enforced.  The
  formal development does not claim a metatheoretic independence proof.
* **The order theory covers `Nat` only.**  `≤` is a linear order with
  totality, trichotomy, decidability and the `x ≤ y ↔ ∃k. x + k = y`
  characterization (`library/nat/order/`), all derived from the fixed order
  axioms.  There is no other order type and no completeness or well-ordering
  statement beyond least elements of nonempty decidable sets.
* **Subtraction is truncated monus.**  `a - a = 0`, `a - b = 0 ↔ a ≤ b`,
  `(a-b)-c = a-(b+c)`, `(a+c)-(b+c) = a-b` and the recovery laws are checked;
  laws such as `b + (a-b) = a` hold only under `b ≤ a`, and there are no
  negative numbers.
* **`≥`, `>` and `↔` are untrusted sugar.**  They exist only in the parser and
  display layer; no kernel constant or axiom names them.  A sugar bug can only
  change or reject a term, never create an unchecked theorem.
* **Deduction is primitive, not expanded to Hilbert A1/A2.**  `deduct` is a
  kernel rule justified by the deduction theorem.  It is not rewritten into
  `ax_imp_1` / `ax_imp_2` plus a syntactic induction, although the two
  presentations are equivalent for closed theorems.  The explicit hypothesis
  set is part of every `Thm`, and only `close` accepts `Γ = ∅`.
* **Classical reasoning is opt-in, not default.**  Negation still means
  `P → False`, and no classical principle follows from the constructive rules.
  The single classical axiom `ax_lem(p) : p ∨ ¬p` is trusted and sort-checked
  like every other schema; it is consistent with the two-valued reading of
  `Prop` that the other axioms already assume.  The executor refuses to use it,
  and refuses to import a derivation that used it, unless the script declares
  `classical` at the top.  That gate is a *policy*, not a kernel restriction: a
  driver built directly on `zeta-core` can call `ax_lem` knowingly, so
  "constructive file" is a claim about the checker's policy.  Because every
  classical step appears as `ax_lem` in the trace, the claim is auditable per
  theorem.  DNE is derived from `ax_lem` in `examples/classical_dne.zp`, not
  assumed separately.
* **Display is an interpretation, not a kernel rule.** General function terms
  remain structural outside quantifiers. Deep inputs use iterative structural
  output instead of predicate interpretation; the kernel never consumes it.
* **First-occurrence rewriting is coarse.**  `rewrite` selects the first
  root-first, left-to-right occurrence; use `rewrite_at` when several occurrences are possible.
* **Sequential checking.**  The dependency graph is explicit and could be checked
  in parallel, but v0.18.0 still checks sequentially.
* **Imports are source replay, not a portable theorem binary.** Paths must be
  available to the checker, imports run sequentially in one kernel, and the
  replay cache is per process.  A cross-run cache would need a proof
  certificate format with its own trusted checker.
* **No proof compression.**  Repeated sub-derivations are shared as terms, but
  repeated proof steps are not yet factored into lemmas.

## How to audit

```console
cargo tree -p zeta-core          # no dependencies
grep -rn "unsafe" crates/zeta-core/src
cargo test -p zeta-core          # kernel rules, sorts and direct proofs
cargo test                       # parser, macros, examples and CLI
python3 tools/verify_pa_catalog.py  # replay all 145 library exports
python3 tools/replay_all.py         # replay every .zp in library/ and examples/
```

The kernel's logical content is short enough to read in one sitting:
[`kernel.rs`](../crates/zeta-core/src/kernel.rs) contains the opaque `Thm`, the
inference rules (`mp`, `congr`, `congr_fun`, `rewrite`, `rewrite_at`,
`forall_intro`, `ex_elim`, `assume`, `deduct`, `close`) and the axiom
constructors;
[`sort.rs`](../crates/zeta-core/src/sort.rs) contains the sort gate.

Deep inputs (depth over 128 or more than 20,000 visited nodes) bypass recursive
View construction and use iterative structural output. The 2,000-level display
regression now passes at the default test-thread stack size, including under a
quantifier. Other kernel/parser/normalizer resource bounds are not claimed.
