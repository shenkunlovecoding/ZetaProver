# ZetaProver project model

Last updated: 2026-12-19 12:04 Asia/Shanghai
Basis: experiment/zp-gpu-local, Math M1 on bbc8d1d; `crates/zeta-syntax`, SPEC.md

ZetaProver is a Rust workspace for machine-generated Hilbert proofs. Proofs are
flat SSA dependency DAGs; canonical terms are hash-consed postfix application
trees. There is no kernel binder syntax, mutable context, goal stack or tactic
state.

- crates/zeta-core: dependency-free trusted arena, sort reconstruction, opaque
  kernel-owned Thm, axioms and inference rules. kernel.rs is the main entry.
- crates/zeta-syntax: untrusted term/script parsing, bracket abstraction,
  proof-producing macros and display. script.rs dispatches execution;
  rules.rs is the parser/CLI action vocabulary. Source helpers `exists_intro`,
  `assume_exists`, `unfold_exists`, `deduct_hyp`, `ex_elim_infer` and
  `generalize_as` expand to primitive calls; `generalize_as` is the explicit-
  predicate path when bracket-abstraction inference is too large.
- A `$term` reference inserts its already elaborated term and is never captured
  by a later lambda. `check` may compare nested quantified targets through
  matching fresh parameters and local combinator normal forms, but requires the
  same free-parameter identities on both sides.
- `Script::declarations` merges aliases and imports for both execution and inline.
  M0 `specialize` records dynamic DAG parents; `witness` opens an assumption
  closed by `finish_witness`. Search catalog trees with `tools/search_library.py`.
- `library/foundation` is the ZF M1 logic scope, excluded from PA. Its catalog
  is rebuilt or checked by `tools/build_foundation_catalog.py [--verify]`.
- crates/zeta-cli: executable checker and text/JSON reports.
- `library`: PA-Core 1.0 arithmetic sources (123 modules, 145 closed exports) and `examples/library`: independent clients. PA-Core keeps `library/catalog.json` and `docs/pa-library.md`; PA-NumberTheory sources are being added under `library/nat/number_theory/` with a separate release catalog/index.
- `examples`: checked closed proof scripts from the kernel milestones.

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

Validation entry points: `cargo test`, `cargo clippy --all-targets`,
`tools/verify_pa_catalog.py`, `tools/replay_all.py`, and
`tools/verify_session.py`. PA-Core is released at v0.17.0. PA-NumberTheory remains
unreleased: B1 is checked in the working tree and catalog; B2 existence and
uniqueness are checked, while B2 remainder properties and B3-B5 remain open.
Milestones require synchronized README/SPEC/GOAL/design/trust/AGENTS and an
automatic commit.
