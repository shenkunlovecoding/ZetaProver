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

The next library step is a parameterized `nat_ind` wrapper that turns these
components into the closed theorem over all natural `a`, `b`, and `c`. Until
that wrapper exists, each component keeps its explicit hypotheses so every
premise remains visible in the Hilbert proof DAG.

## Earlier arithmetic sources

- `plus_zero_universal.zp` and `zero_plus_universal.zp` are the M2/M3
  induction references.
- `compound_plus_zero.zp` and `compound_left_zero_congr.zp` demonstrate Nat
  closure and nested-term rewriting.
- `succ_separation.zp`, `succ_injective_zero_succ.zp`, and
  `succ_cancel_imported.zp` cover successor separation and imported cancellation.
