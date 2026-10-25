# ZetaProver arithmetic proof sources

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

## Earlier arithmetic sources

- `plus_zero_universal.zp` and `zero_plus_universal.zp` are the M2/M3
  induction references.
- `compound_plus_zero.zp` and `compound_left_zero_congr.zp` demonstrate Nat
  closure and nested-term rewriting.
- `succ_separation.zp`, `succ_injective_zero_succ.zp`, and
  `succ_cancel_imported.zp` cover successor separation and imported cancellation.
