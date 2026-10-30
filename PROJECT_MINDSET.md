# ZetaProver project model

Last updated: v0.16.0 (PA-Core 1.0)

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
- library: PA-Core 1.0 arithmetic modules with a generated catalog;
  examples/library holds client proofs that import them.
- examples: checked closed proof scripts from the kernel milestones.

Every theorem proposition passes a transactional sort gate. Thm carries an
immutable interned hypothesis set. mp/congr/rewrite union hypotheses; deduct
removes one existing hypothesis; close rejects nonempty sets. forall_intro
checks freshness in both predicate and hypotheses. Kernel and arena ownership
prevent cross-instance theorem or term reuse.

False is a reserved Prop constant; ax_false_elim(P) proves False → P, not False.
Surface (P ¬) elaborates to P → False; bare ¬ is C → False. Contradiction uses
mp; negation introduction uses deduct. The only classical axiom is the opt-in
ax_lem, available in files that declare `classical`. Lambda uses unregistered
fresh atoms and compiles to I/K/B/C/S/Φ; S handles duplication at Nat, Prop and
function sorts, while Φ is a guarded Nat-to-Prop optimization. Macro
normalization produces primitive proof steps and lifts prefix equations with
congr. Addition preserves naturality through the checked ax_natp_plus schema.
Deep display uses iterative structural output past depth 128 or 20,000 nodes.

Existential quantification is Nat-only and dual to forall: ax_ex_intro supplies
a witness, while the primitive ex_elim rule consumes an open p x → q derivation
and enforces x∉p, x∉q, x∉Γ through the same helpers as forall_intro.
ax_iff_intro is propositional extensionality and completes the ax_iff_left/right
eliminators; iff_intro is its untrusted macro. ≤ and < are primitive
Nat→Nat→Prop relations with a ten-axiom Peano order basis; ≥, > and ↔ are
zero-cost parser sugar and have no kernel constants. Conjunction ∧ is primitive
and constructive (ax_and_intro/left/right), used for natp-carrying witnesses in
`∃ᴺx. P(x)`.

PA-Core 1.0 adds no arithmetic axiom. Its layers are logic, nat/basic, add,
order, sub, mul and induction; every public export is closed and registered in
library/catalog.json with its exact RPN and primitive dependency footprint.
Imports are source replay inside the owning kernel with a per-run cache and a
32-level nested path cap; Thm is never deserialized.

Validation: cargo test (269 tests), cargo clippy --all-targets, and the two
release scripts tools/verify_pa_catalog.py and tools/replay_all.py. Milestones
require synchronized README/SPEC/GOAL/design/trust/AGENTS and an automatic
commit. Remaining main scope: PA-NumberTheory 1.0 (divisibility, division with
remainder, gcd/lcm, primes, finite encodings), proof compression and parallel
checking.
