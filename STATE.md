# Active work

Goal: grow the checked Peano fragment into a reusable arithmetic library:
first an indexed theorem library with parameterized aliases, then
commutativity and distributivity lemmas on top of the checked quantifier and
order layer.
Acceptance: executable closed proofs, primitive checked traces, synchronized
trust/language documentation, and committed verified milestones.

Stable anchor: `main` at v0.10.0 (existential quantifier, propositional
extensionality and primitive order). The kernel provides polymorphic `S` /
`ax_S`, bracket abstraction with guarded Φ and type-safe η, checked same-kernel
imports (32-level nested cap), `False` and defined negation, the `exfalso` /
`deduct_mp` / `deduct2` / `iff_intro` source macros, successor nonzero and
injectivity, `ax_natp_plus`, `ax_ex_intro` + `ex_elim`, `ax_iff_intro`, and the
primitive `≤` / `<` order axioms.

Validation channel: local. Reuse the evidence while executable inputs stay
unchanged; documentation and version changes do not require repetition.
- `cargo test` passes 196 tests including the doctest at the default stack size.
- `cargo clippy --all-targets` is clean.
- All 29 `examples/*.zp` scripts check, including the new existential, iff and
  order examples and the 47-step `zero_plus_universal_short.zp`.

Next continuation: organize the theorem library (index plus parameterized
aliases), then prove commutativity / distributivity and order/existential
lemmas on top of `ax_natp_plus`, `ax_nat_ind`, `ex_elim` and the order axioms.
Imports must replay and re-check in the owning kernel; never deserialize `Thm`.
The overall goal remains active and must not be marked complete yet.
