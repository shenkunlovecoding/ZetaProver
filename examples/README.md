# ZetaProver checked proof sources

These scripts are checked proof sources, not trusted shortcuts. `import` replays
all source steps in the caller's kernel and preserves `NAME::` / `import/`
trace labels.

## Addition associativity components

- `plus_assoc_zero.zp` — base-shaped component:
  `natp(a) → natp(b) → (a + b) + 0 = a + (b + 0)`.
- `plus_assoc_succ.zp` — successor component with an explicit induction
  hypothesis:
  `IH → natp(a) → natp(b) → natp(c) →
  (a + b) + succ(c) = a + (b + succ(c))`.
- `imported_plus_assoc_zero.zp` — replay and compose the base component.
- `imported_plus_assoc_succ.zp` — replay and compose the successor component.
- `plus_assoc_components.zp` — unified entrypoint importing both components and
  composing the successor case.

The complete proof is now available:

- `plus_assoc_induct_c.zp` — 111-step induction wrapper with explicit Nat
  conditions on a,b and a universal conclusion over c.
- `plus_assoc_universal.zp` — 161-step closed universal theorem over a,b,c.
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
  (574 steps; imports the three helper lemmas).
- `le_exists_add.zp` — `∀a b. natp a → natp b → ((a ≤ b) = ∃k. a + k = b)`
  (779 steps including imports).
- `plus_eq_le.zp` — `a + k = b → a ≤ b`, the backward half packaged as a
  direct implication.
- `order_more.zp` — addition monotonicity/cancellation axiom instances.

`a - b = 0 ↔ a ≤ b`, `(a - b) - c = a - (b + c)` and trichotomy are the next
targets; the proof plans are in `docs/design.md`.

## Earlier arithmetic sources

- `plus_zero_universal.zp` and `zero_plus_universal.zp` are the M2/M3
  induction references.
- `compound_plus_zero.zp` and `compound_left_zero_congr.zp` demonstrate Nat
  closure and nested-term rewriting.
- `succ_separation.zp`, `succ_injective_zero_succ.zp`, and
  `succ_cancel_imported.zp` cover successor separation and imported cancellation.
