# Active work

Goal: make ZetaProver usable for Peano arithmetic proofs through False/negation,
full bracket abstraction, checked lemma imports, and a reusable arithmetic library.
Acceptance: executable closed proofs, primitive checked traces, synchronized trust
and language documentation, and committed verified milestones.

Stable anchor: v0.6.0 S abstraction milestone, based on 34419cc on main.
- Added polymorphic `S` / `ax_S(f,g,x) : S f g x = f x (g x)` with transactional
  sort checking and reserved-constant freshness protection.
- Bracket abstraction now uses S for general variable duplication and guarded Φ
  only when the body is inferred as Prop with a Nat parameter.
- `Kernel::atom_term` preserves unregistered binder identity in function heads.
- Added `examples/double_reflexivity.zp`: `∀n. n + n = n + n` in 3 source steps.
- Deep display checks depth/node budgets iteratively and falls back to iterative
  structural rendering; 2,000-level term and quantified variant pass default stack.
- Local validation: `cargo test` passed 138 tests including doctest; `cargo clippy
  --all-targets` passed. Targeted S trace comparison also passed.
- README, SPEC, GOAL, design, trust and AGENTS synchronized for v0.6.0.

Validation channel: local only. Reuse the evidence above while executable inputs
remain unchanged; documentation/version changes do not need repetition.

Next continuation: add checked same-kernel lemma imports, then successor nonzero
and injectivity axioms/lemmas, followed by a reusable Peano arithmetic library.
Imports must replay/check in the owning kernel; never deserialize Thm. The overall
goal remains active and must not be marked complete yet.
