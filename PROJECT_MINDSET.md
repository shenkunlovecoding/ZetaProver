# ZetaProver project model

Last updated: 2026-10-25 03:01 UTC
Basis: v0.5.0 logical foundation worktree, based on f6e9e78

ZetaProver is a Rust workspace for machine-generated Hilbert proofs. Proofs are
flat SSA dependency DAGs; canonical terms are hash-consed postfix application
trees. There is no kernel binder syntax, mutable context, goal stack or tactic
state.

- crates/zeta-core: dependency-free trusted arena, sort reconstruction, opaque
  kernel-owned Thm, axioms and inference rules. kernel.rs is the main entry.
- crates/zeta-syntax: untrusted term/script parsing, bracket abstraction,
  proof-producing macros and display. script.rs dispatches execution;
  rules.rs is the parser/CLI action vocabulary.
- crates/zeta-cli: executable checker and text/JSON reports.
- examples: checked closed proof scripts. zero_plus_universal_short.zp is the
  compact induction reference; its explicit counterpart has 52 primitive steps.

Every theorem proposition passes a transactional sort gate. Thm carries an
immutable interned hypothesis set. mp/congr/rewrite union hypotheses; deduct
removes one existing hypothesis; close rejects nonempty sets. forall_intro
checks freshness in both predicate and hypotheses. Kernel and arena ownership
prevent cross-instance theorem or term reuse.

False is a reserved Prop constant; ax_false_elim(P) proves False → P, not False.
Surface (P ¬) elaborates to P → False; bare ¬ is C → False. Contradiction uses
mp; negation introduction uses deduct. No classical double-negation elimination
is assumed. Lambda uses unregistered fresh atoms and compiles to I/K/B/C/Φ;
Φ is Prop-valued and cannot handle Nat-valued duplication. Macro normalization
produces primitive proof steps and lifts prefix equations with congr.

Validation is local for the current batch. RUST_MIN_STACK=8388608 cargo test
passes 129 tests (including the doctest); cargo clippy --all-targets is clean.
Plain cargo test hit stack overflow in the existing 2000-level recursive display
test on the current toolchain. Bounded-depth display is an open follow-up.

Milestones require synchronized README/SPEC/GOAL/design/trust/AGENTS and an
automatic commit. See STATE.md for current continuation. Remaining main scope:
complete abstraction, checked lemma imports, successor separation, arithmetic
library. Imports must replay/check in the owning kernel; never deserialize Thm.
