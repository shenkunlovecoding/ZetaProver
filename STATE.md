# Active work

Goal: grow the checked Peano fragment into a reusable arithmetic library:
first an indexed theorem library with parameterized aliases, then
associativity, commutativity and distributivity lemmas.
Acceptance: executable closed proofs, primitive checked traces, synchronized
trust/language documentation, and committed verified milestones.

Stable anchor: `main` at 8e316b7, v0.9.0 (`ax_natp_plus` Nat addition closure).
The kernel already provides polymorphic `S` / `ax_S`, bracket abstraction with
guarded Φ and type-safe η, checked same-kernel imports (32-level nested cap),
`False` and defined negation, the `exfalso` / `deduct_mp` source macros,
successor nonzero and injectivity, and `ax_natp_plus`.

Validation channel: local. Reuse the evidence while executable inputs stay
unchanged; documentation and version changes do not require repetition.
- `cargo test` passes 173 tests including the doctest at the default stack size.
- `cargo clippy --all-targets` is clean.
- All 24 `examples/*.zp` scripts check, including the 47-step
  `zero_plus_universal_short.zp` and the imported-lemma pair.

Next continuation: organize the theorem library (index plus parameterized
aliases), then prove associativity / commutativity / distributivity on top of
`ax_natp_plus` and `ax_nat_ind`. Imports must replay and re-check in the owning
kernel; never deserialize `Thm`. The overall goal remains active and must not be
marked complete yet.
