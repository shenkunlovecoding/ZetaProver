# Active work

Goal: grow the checked Peano fragment into a reusable arithmetic library:
the library/import layer is in place (v0.13.0: multi-theorem exports, private
parameter scopes, import-time substitution, per-run replay cache), so the next
step is filling it with commutativity and distributivity lemmas on top of the
checked quantifier and order layer.
Acceptance: executable closed proofs, primitive checked traces, synchronized
trust/language documentation, and committed verified milestones.

Stable anchor: `main` at v0.13.0 (library imports: `@lib::step` exports,
`param@lib` private parameter atoms, `(param := term)` substitutions, per-run
replay cache; kernel rules and axioms unchanged). The kernel provides
polymorphic `S` /
`ax_S`, bracket abstraction with guarded Φ and type-safe η, checked source
imports (32-level nested cap), `False` and defined negation, the `exfalso` /
`deduct_mp` / `deduct2` / `iff_intro` / `weaken` source macros, successor
nonzero and injectivity, `ax_natp_plus`, `ax_ex_intro` + `ex_elim`,
`ax_iff_intro`, the primitive `≤` / `<` order axioms, `-` with its recursion
axioms, `∨`, `congr_fun`, `ax_imp_1`, and addition monotonicity/cancellation.

Validation channel: local. Reuse the evidence while executable inputs stay
unchanged; documentation and version changes do not require repetition.
- `cargo test` passes 228 tests including the doctest at the default stack size.
- `cargo clippy --all-targets` is clean.
- All 43 `examples/*.zp` scripts check, including the subtraction/order
  library (`sub_add.zp` 562 steps, `le_exists_add.zp` 767 steps including
  imports), the 47-step `zero_plus_universal_short.zp`, the 109-step
  `left_succ_plus.zp` that uses `inst` + `generalize`, and the four new
  `library_*.zp` import examples.

Next continuation: finish the subtraction/order library
(`a-b=0 ↔ a≤b`, `(a-b)-c = a-(b+c)`, trichotomy), then prove commutativity /
distributivity in `library_*.zp` files on top of `ax_natp_plus`, `ax_nat_ind`,
`ex_elim`, `sub_add` and the order axioms.
Imports must replay and re-check in the owning kernel; never deserialize `Thm`.
The per-run import cache reuses only `Thm` values this kernel already produced.
The overall goal remains active and must not be marked complete yet.
