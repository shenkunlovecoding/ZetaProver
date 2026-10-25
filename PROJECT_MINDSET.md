# ZetaProver project model

Last updated: 2026-10-25 04:55 UTC
Basis: v0.9.0 Nat addition closure commit 8e316b7 on main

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
is assumed. Lambda uses unregistered fresh atoms and compiles to I/K/B/C/S/Φ;
S handles duplication at Nat, Prop and function sorts, while Φ is a guarded
Nat-to-Prop optimization. Macro normalization produces primitive proof steps and
lifts prefix equations with congr. Addition preserves naturality through the
checked ax_natp_plus schema. Deep display uses iterative structural output past
depth 128 or 20,000 nodes.

Validation is local for the current batch. cargo test passes 173 tests (including
the doctest) at the default stack size; cargo clippy --all-targets is clean.

Milestones require synchronized README/SPEC/GOAL/design/trust/AGENTS and an
automatic commit. See STATE.md for current continuation. Remaining main scope:
theorem-library organization with parameterized aliases, and a Peano lemma
library. Imports replay/check in the owning kernel with a 32-level nested path
cap; never deserialize Thm.
