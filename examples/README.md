# ZetaProver checked proof sources

These scripts are checked proof sources, not trusted shortcuts. `import` replays
all source steps in the caller's kernel and preserves `NAME::` / `import/` trace
labels. A file is a library module: `@lib` is its conclusion, `@lib::step`
every named step, `$lib::term` every term definition, and `$lib::param` a
private parameter atom. `(param := term)` instantiates a schema at import time,
and a repeated import within one run is reused with `import/cached/` labels.

## Term references and existential witnesses

A `$name` reference inserts the term that was already elaborated by its
`term name = ...` definition. It is not textual substitution and does not
rebind that term's free parameters under a later `λ`. Put applications that
depend on a lambda-bound parameter inside the lambda body, or define the helper
with that parameter explicitly abstracted.

For repeated guarded witnesses, these source macros keep the exact existential
predicate in one place while expanding to the same checked kernel calls:

```text
term nat_witness = λx. ((x natp) (x P) ∧)
packed = exists_intro($nat_witness, witness, @pair_proof)
h_witness = assume_exists(@packed, x)
branch = ...                         # derive q from the exact hypothesis P(x)
result = ex_elim_infer(x, q, @packed, @branch)
```

`exists_intro` expands to `fold_pred`, `ax_ex_intro`, and `mp`. For Nat witnesses,
include the explicit `natp` guard in the predicate. `assume_exists` reads the
exact predicate from an existential theorem and introduces `p x`; `unfold_exists`
unfolds that same witness instance; `ex_elim_infer` uses that predicate with the
primitive kernel rule. `deduct_hyp` discharges the exact proposition from an
`assume` step. These helpers remove duplicate RPN spellings. They do not identify
equivalent predicates or relax the kernel's eigenparameter freshness checks. For a
large theorem, `generalize_as(p, x, @p_x)` uses the named family directly and
expands to the same `fold_pred` plus primitive `forall_intro` path as the explicit
version above; the kernel still validates `p x` and eigenparameter freshness.

## Addition associativity components

- `plus_assoc_zero.zp` — base-shaped component:
  `natp(a) → natp(b) → (a + b) + 0 = a + (b + 0)`.
- `plus_assoc_succ.zp` — successor component with an explicit induction
  hypothesis:
  `IH → natp(a) → natp(b) → natp(c) →
  (a + b) + succ(c) = a + (b + succ(c))`.
- `imported_plus_assoc_zero.zp` — replay and compose the base component,
  imported with `(a := a, b := b)` so the component shares this file's
  parameters.
- `imported_plus_assoc_succ.zp` — same for the successor component, with
  `(a := a, b := b, c := c)`.
- `plus_assoc_components.zp` — unified entrypoint importing both components and
  composing the successor case.

The complete proof is now available:

- `plus_assoc_induct_c.zp` — 111-step induction wrapper with explicit Nat
  conditions on a,b and a universal conclusion over c.
- `plus_assoc_universal.zp` — 161-step closed universal theorem over a,b,c
  (imports the induction wrapper at `(a := a, b := b)`).
- `plus_assoc_instantiated.zp` — 221-step import and specialization at the
  compound argument a=0+0, with b=c=0.

All counts include source replay and macro expansion. No associativity axiom
is added. The next arithmetic milestones are commutativity and distributivity.

## Existential, equivalence and order sources

- `exists_zero.zp` — `∃n. n = 0`, built with `ax_ex_intro` and `fold_pred`.
- `exists_elim.zp` — `(∃n. n = 0) → (∃n. 0 = n)`, the canonical
  `ex_elim` pattern with an explicit eigenparameter and `deduct`.
- `iff_intro.zp` — `natp(0) = natp(I 0)`, combining both implications through
  `ax_iff_intro` / `iff_intro`; `↔` is surface sugar for `=`.
- `order_basics.zp` — `x < succ x` from `ax_le_refl` and `ax_le_succ_lt`.
- `order_sugar.zp` — `1 ≥ 0` accepted as the zero-cost surface sugar for the
  primitive `0 ≤ 1`.

No `≥`, `>` or `↔` kernel constant is introduced.

## Truncated subtraction and order library

- `sub_basics.zp` — the subtraction recursion axiom instance
  `succ a - succ b = a - b`.
- `or_basics.zp` — `∨` introduction plus `weaken`.
- `left_succ_plus.zp` — `∀a b. natp a → natp b → succ a + b = succ (a + b)`
  (109 steps, closed over a).  Written with the point-free helpers: `inst`
  reads the predicate off each axiom, `generalize` infers the induction-step
  predicate and closes it, and a readable `λ` target is used in `check`.
- `point_free_helpers.zp` — `inst`, `normalize` and `generalize` on
  `ax_plus_0`, reconstructing `∀a. natp a → a + 0 = a` with the predicate
  inferred by bracket abstraction.
- `le_self_plus.zp` — `∀a k. natp a → natp k → a ≤ a + k` (76 steps).
- `nat_cases.zp` — `∀b. natp b → (b = 0 ∨ ∃k. b = succ k)` (98 steps).
- `sub_self.zp` — `∀a. natp a → a - a = 0` (87 steps).
- `sub_add.zp` — `∀a b. natp a → natp b → (b ≤ a → b + (a - b) = a)`
  (562 steps; imports the three helper lemmas).
- `le_exists_add.zp` — `∀a b. natp a → natp b → ((a ≤ b) = ∃k. a + k = b)`
  (767 steps including imports).
- `plus_eq_le.zp` — `a + k = b → a ≤ b`, the backward half packaged as a
  direct implication.
- `order_more.zp` — addition monotonicity/cancellation axiom instances.

`a - b = 0 ↔ a ≤ b`, `(a - b) - c = a - (b + c)` and trichotomy are the next
targets; the proof plans are in `docs/design.md`.

## Multiplication

- `mul_one.zp` — `natp a → a * 1 = a` (36 steps): the successor recursion
  equation at `y = 0`, the zero equation, and right identity of `+`.
- `mul_two.zp` — `natp a → a * 2 = a + a` (77 steps).  Imports `mul_one.zp`
  with `(a := a)`, instantiates the universal lemma and rewrites it into
  `ax_mul_succ`; no copy-pasted specialization file is needed.
- `zero_mul.zp` — `natp a → 0 * a = 0` (76 steps) by `nat_ind` on `a`.

`*` is primitive (`ax_mul_0`, `ax_mul_succ`, `ax_natp_mul`); `natp` closure
comes from `ax_natp_mul`, and the successor equation stays inside Nat through
`ax_natp_plus`.  Commutativity and distributivity are the next targets.

## Classical opt-in

- `classical_dne.zp` — `¬¬p → p` derived from the single classical axiom
  `ax_lem` plus `ax_or_elim` / `exfalso` (14 steps).  The file declares
  `classical`, so it is not part of the constructive subset.
- `classical_use.zp` — imports that lemma with `(p := (0 0 =))` and proves
  `0 = 0` (19 steps).  Its own `classical` declaration is required by the import
  gate.

A file without the declaration cannot call `ax_lem` and cannot import either
one of these; the error names the missing declaration.

## Earlier arithmetic sources

- `plus_zero_universal.zp` and `zero_plus_universal.zp` are the M2/M3
  induction references.
- `compound_plus_zero.zp` and `compound_left_zero_congr.zp` demonstrate Nat
  closure and nested-term rewriting.
- `succ_separation.zp` covers successor separation; `succ_cancel_imported.zp`
  instantiates `library_param.zp` at `(x := 0, y := (0 succ))` and discharges
  the resulting equality premise.

## Library imports

- `library_multi.zp` — a three-item library: a closed `natp(0)` theorem, a
  `term` definition and an open `assume` derivation.
- `library_use.zp` — imports it and uses `@multi::w`, `@multi`,
  `@multi::h` (discharged with `deduct`) and `$multi::zero_natp`.
- `library_param.zp` — successor injectivity as a schema with free parameters
  `x` and `y`.
- `library_param_use.zp` — imports that schema twice, at
  `(x := 0, y := (0 succ))` and `(x := a, y := b)`, getting two independent
  theorems.
