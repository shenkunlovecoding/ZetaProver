# Active work

Goal: grow the checked Peano fragment into a reusable arithmetic library:
the library/import layer is in place (v0.13.0: multi-theorem exports, private
parameter scopes, import-time substitution, per-run replay cache) and
multiplication is primitive as of v0.14.0, so the next step is filling the
library with multiplication commutativity and distributivity lemmas on top of
the checked quantifier and order layer.
Acceptance: executable closed proofs, primitive checked traces, synchronized
trust/language documentation, and committed verified milestones.

Stable anchor: `main` at v0.15.0 (opt-in classical layer: the single axiom
`ax_lem`, a `classical` file declaration, and an executor gate on use;
multiplication with its Peano recursion axioms; library imports with
`@lib::step` exports, `param@lib` private parameter atoms, `(param := term)`
substitutions and the per-run replay cache). The kernel provides
polymorphic `S` /
`ax_S`, bracket abstraction with guarded Φ and type-safe η, checked source
imports (32-level nested cap), `False` and defined negation, the `exfalso` /
`deduct_mp` / `deduct2` / `iff_intro` / `weaken` source macros, successor
nonzero and injectivity, `ax_natp_plus`, `ax_ex_intro` + `ex_elim`,
`ax_iff_intro`, the primitive `≤` / `<` order axioms, `-` with its recursion
axioms, `∨`, `congr_fun`, `ax_imp_1`, addition monotonicity/cancellation, and
multiplication.  Multiplication's successor equation keeps its result inside Nat
through `ax_natp_plus`; `x * 0 = 0` is unguarded on purpose.

Validation channel: local. Reuse the evidence while executable inputs stay
unchanged; documentation and version changes do not require repetition.
- `cargo test` passes 242 tests including the doctest at the default stack size.
- `cargo clippy --all-targets` is clean.
- All 48 `examples/*.zp` scripts check, including the subtraction/order
  library (`sub_add.zp` 562 steps, `le_exists_add.zp` 767 steps including
  imports), the 47-step `zero_plus_universal_short.zp`, the 109-step
  `left_succ_plus.zp` that uses `inst` + `generalize`, the four `library_*.zp`
  import examples, the three multiplication examples
  (`mul_one.zp` 36 steps, `mul_two.zp` 77 steps, `zero_mul.zp` 76 steps), and
  the two classical examples (`classical_dne.zp` 14 steps, `classical_use.zp`
  19 steps).
- Every non-classical example checks without a `classical` declaration; the two
  classical examples require it, and importing them from a constructive file is
  rejected by the gate.

Next continuation: prove multiplication commutativity and distributivity
(`succ a * b = a * b + b`, `a * (b + c) = a*b + a*c`) in `library_*.zp` files,
then finish the subtraction/order library (`a-b=0 ↔ a≤b`, `(a-b)-c = a-(b+c)`,
trichotomy) on top of `ax_mul_0`, `ax_mul_succ`, `ax_natp_plus`, `ax_nat_ind`,
`ex_elim`, `sub_add` and the order axioms.  Prefer constructive proofs and the
decidability lemmas (`a = b ∨ a ≠ b`, `a ≤ b ∨ b ≤ a`) before reaching for the
`classical` layer; when a theorem genuinely needs `ax_lem`, keep it in a
`classical`-declared file so the constructive subset stays greppable.
Imports must replay and re-check in the owning kernel; never deserialize `Thm`.
The per-run import cache reuses only `Thm` values this kernel already produced.
The overall goal remains active and must not be marked complete yet.
