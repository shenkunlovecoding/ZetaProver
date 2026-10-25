# Active work

Goal: make ZetaProver usable for Peano arithmetic proofs through False/negation,
full bracket abstraction, checked lemma imports, and a reusable arithmetic library.
Acceptance: executable closed proofs, primitive checked traces, synchronized trust
and language documentation, and committed verified milestones.

Stable anchor: v0.5.0 logical foundation, based on f6e9e78 on main.
- Reserved False : Prop; ax_false_elim(P) : False → P.
- Surface (P ¬) elaborates to P → False; bare ¬ is C → False.
- Contradiction uses mp; negation introduction uses deduct. Both preserve the
  existing hypothesis discipline. No classical double-negation elimination.
- Executable examples: not_false.zp (2 steps), double_negation_intro.zp (5 steps).
- Local validation: RUST_MIN_STACK=8388608 cargo test passed all 129 tests,
  including the doctest; cargo clippy --all-targets passed. CLI checks run by
  integration tests include both new examples and JSON hypothesis output.
- A plain cargo test failed with stack overflow in the existing 2000-level
  recursive display test. The 8 MiB test-thread stack is an explicit workaround,
  not evidence of default-stack success. Bounded-depth rendering remains open.
- README, SPEC, GOAL, design, trust and AGENTS synchronized for v0.5.0.

Validation channel: local only. Reuse the evidence above while executable inputs
remain unchanged; version metadata/documentation changes do not need repetition.

Next continuation: fix display stack usage with a bounded or iterative structural
renderer, validating the affected deep-term test at default stack size. Then add
complete Nat-valued bracket abstraction, checked same-kernel lemma imports,
successor nonzero/injectivity and a reusable arithmetic library. These remain open;
the overall goal is active and must not be marked complete yet.
