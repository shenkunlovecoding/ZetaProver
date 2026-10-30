# ZetaProver Goals

## Checked classical opt-in milestone

v0.15.0 adds an opt-in classical layer.  The kernel gains exactly one classical
axiom; the "is this file classical?" decision is an executor policy, not a
kernel rule.

- `ax_lem(p) : p ∨ ¬p` — sort-checked like every other schema, consistent with
  the two-valued reading of `Prop` that the other axioms already assume.
- A script may begin with a single `classical` declaration (case-insensitive,
  first statement).  Without it, using `ax_lem` is an execution error; importing
  a proof whose derivation used it is also an error.
- The gate is on **use**, not on the declaration, so a file that declares
  `classical` but proves its theorem constructively stays importable from
  constructive files.  Classicality propagates through imports and through the
  per-run import cache.
- DNE (`¬¬p → p`) is not a second axiom: `examples/classical_dne.zp` derives it
  from `ax_lem` with `ax_or_elim` and `exfalso` in 14 steps, and
  `examples/classical_use.zp` instantiates it at `0 = 0` via `(p := (0 0 =))`.
- Every classical step is an explicit `ax_lem` in the trace, so
  `grep ax_lem examples/*.zp` audits classicality per theorem (the analogue of
  Lean's `#print axioms`).

## Checked multiplication milestone

v0.14.0 adds primitive multiplication `* : Nat → Nat → Nat` with the two Peano
recursion equations and `natp` closure.  The rest of the kernel is unchanged.

- `ax_mul_0(x)`: `x * 0 = 0`.  Unguarded, so `t * 0` can be rewritten before
  `natp t` is available.
- `ax_mul_succ(x, y)`: `natp x → natp y → x * succ y = x + x * y`.  The
  right-hand side stays in `Nat` through `ax_natp_plus`, so induction on the
  second factor is usable.
- `ax_natp_mul(x, y)`: `natp x → natp y → natp (x * y)`.
- `*` renders infix in `pretty`; the sort gate rejects non-Nat arguments.

Checked examples: `examples/mul_one.zp` proves `natp a → a * 1 = a` in 36 steps;
`examples/mul_two.zp` reuses it through
`import one = "mul_one.zp" (a := a)` and proves `natp a → a * 2 = a + a` in 77
steps; `examples/zero_mul.zp` proves `natp a → 0 * a = 0` by `nat_ind` in 76
steps.  Commutativity, distributivity and a larger multiplication library
remain open.

## Checked library-import milestone

v0.13.0 turns `import` from "one theorem per file" into a library mechanism.
The kernel rules, axioms and sort semantics are unchanged; only two untrusted
support APIs were added (`Kernel::scoped_atom`, `Kernel::is_constant_name`).

- **Multi-theorem exports.**  A file exports every named step (`@lib::step`,
  including open `assume` derivations), its `term` definitions (`$lib::term`)
  and its conclusion (`@lib`).  `examples/library_multi.zp` publishes three
  items; `examples/library_use.zp` uses all of them.
- **Private parameters.**  A free atom of an imported file becomes a distinct
  kernel atom displayed `param@lib` and addressed as `$lib::param`.  Importing a
  lemma can no longer pin the importer's atoms of the same spelling; two sibling
  libraries may use `a` at different sorts.  Regression:
  `imported_parameters_get_a_private_atom_namespace`.
- **Import-time substitution.**  `import inj = "library_param.zp"
  (x := 0, y := (0 succ))` elaborates the arguments in the importing scope and
  replays the file, so a schema file replaces a hand-written specialization.
  `examples/library_param_use.zp` instantiates the same file twice;
  `examples/succ_cancel_imported.zp` no longer needs a concrete duplicate.
- **Per-run replay cache.**  Imports are keyed by canonical path, source digest,
  source text and substitutions; a diamond import is checked once and its reuse
  is marked `import/cached/` in the trace.  Nothing is deserialized, so the
  cache cannot make a theorem appear.

## Checked point-free helper milestone

v0.12.0 adds three untrusted derived macros and a readable `check` comparison.
The kernel rules and axioms are unchanged.

- `inst(@∀p, x)` reads `p` off the universal theorem, applies
  `ax_forall_inst` + `mp`, and normalizes the instance.  Callers no longer
  repeat the point-free predicate.
- `generalize(x, @thm)` infers `p = [x]thm` by bracket abstraction, proves
  `p x = thm` with a shortest reduction chain (not the full normal form, so
  predicates applied to non-variable arguments keep their shape), folds the
  theorem back to `p x`, and applies `forall_intro`.
- `normalize(@thm)` contracts every `I/K/B/C/S/Φ` redex in one call.
- `check` accepts a readable `λ` target; both sides are normalized at a fresh
  parameter before comparing, and a mismatch is still rejected.

Checked examples: `examples/point_free_helpers.zp` reconstructs
`∀a. natp a → a + 0 = a` with an inferred predicate, and
`examples/left_succ_plus.zp` is rewritten with `inst` + `generalize`
(109 steps, down from 121).

## Checked truncated-subtraction and order-library milestone

v0.11.0 adds primitive truncated subtraction `-` with
`a - 0 = a`, `0 - b = 0`, `succ a - succ b = a - b` and `natp` closure,
plus disjunction `∨`, function congruence (`congr_fun`), Hilbert A1
(`ax_imp_1` / `weaken`), and addition monotonicity/cancellation for `≤`.

Checked executable lemmas: `succ a + b = succ (a+b)`
(`examples/left_succ_plus.zp`), `a ≤ a+k` (`le_self_plus.zp`),
`b = 0 ∨ ∃k. b = succ k` (`nat_cases.zp`), `a - a = 0` (`sub_self.zp`),
`b ≤ a → b + (a-b) = a` (`sub_add.zp`), `a ≤ b = ∃k. a+k=b`
(`le_exists_add.zp`), and `a+k=b → a≤b` (`plus_eq_le.zp`).  `order_more.zp` checks the
monotonicity/cancellation axioms.

Remaining targets: `a - b = 0 ↔ a ≤ b`, `(a-b)-c = a-(b+c)` and trichotomy
`a < b ∨ a = b ∨ b < a`.  Their proof plans are in `docs/design.md`.

## Checked quantifier and order milestone

`examples/exists_zero.zp` proves `∃n. n = 0` through `ax_ex_intro`.
`examples/exists_elim.zp` proves `(∃n. n = 0) → (∃n. 0 = n)` through the
primitive `ex_elim` rule, which shares the eigenparameter discipline with
`forall_intro` (`x ∉ p`, `x ∉ q`, `x ∉ Γ`).

`examples/iff_intro.zp` proves `natp(0) = natp(I 0)` through `ax_iff_intro`
(propositional extensionality) and the `iff_intro` macro, completing the
`ax_iff_left` / `ax_iff_right` elimination pair.  `examples/order_basics.zp`
derives `x < succ x` from the primitive `≤` / `<` axioms, and
`examples/order_sugar.zp` checks `1 ≥ 0` as the zero-cost surface sugar for
`0 ≤ 1`.  No `≥`, `>` or `↔` kernel constants are introduced.

## Checked associativity milestone

`examples/plus_assoc_induct_c.zp` combines imported base and successor proofs
with `nat_ind`. `examples/plus_assoc_universal.zp` generalizes the remaining
parameters, proving universal addition associativity in 161 primitive steps:
`∀a. natp(a) → ∀b. natp(b) → ∀c. natp(c) → (a+b)+c = a+(b+c)`.
`examples/plus_assoc_instantiated.zp` demonstrates imported reuse at a compound
argument in 221 steps. The kernel is unchanged. Commutativity, distributivity,
and indexed/parameterized source aliases remain open.

## Current Objective

**Current version: v0.15.0.**  The Rust baseline, the two universal milestones of
v0.2.0 and the first genuine induction proof are complete.  That phase added the
three ingredients the induction proof needs:

- the successor recursion equation of addition,
  `x + succ y = succ (x + y)`;
- a Hilbert deduction layer (`assume` / `deduct` / `close`) with **explicit,
  immutable hypothesis sets**, not a Gentzen context;
- an executable proof of `∀n. natp n → 0 + n = n` by `ax_nat_ind`.

v0.4.0 adds the tooling layer on top:

- a `λx. body` surface syntax elaborated by bracket abstraction into
  `I`, `K`, `B`, `C`, `Φ`;
- derived macros `unfold_pred(@thm, p, x)` and `fold_pred(@thm, p, x)` that move
  between a point-free predicate and its combinator normal form;
- `examples/zero_plus_universal_short.zp`, the lambda + macro version of M3
  (18 source steps / 47 primitive checked steps).

v0.5.0 adds `False : Prop`, `ax_false_elim(P) : False → P`, and defined
negation `(P ¬) = (P False →)`. Checked examples prove `¬False` in 2 steps and
`P → ¬¬P` in 5 primitive steps. Contradiction and negation introduction reuse
`mp` and `deduct`, preserving the explicit hypothesis discipline. Classical
double-negation elimination is not provided.

v0.6.0 adds polymorphic S abstraction, including Nat/Prop/function duplication
and nested binders. `examples/double_reflexivity.zp` proves
`∀n. n + n = n + n` in three source proof steps. S prefix normalization is
compared step-for-step with primitive calls, including hypothesis sets. The
existing M3 proof keeps its compact representation and 47-step trace. Deep
structural display now uses an explicit stack and passes its 2,000-level
regression at the default thread-stack size.

v0.7.0 adds checked same-kernel lemma imports with audited primitive traces and
relative nested paths. `examples/imported_zero.zp` reuses the checked `0 + 0 = 0`
theorem from another script instead of rebuilding it.

v0.8.0 adds Peano successor separation (`ax_succ_ne_zero`,
`ax_succ_injective`), the primitive-trace `exfalso` and `deduct_mp` source
macros, and the executable `examples/succ_separation.zp` /
`examples/succ_cancel_imported.zp` pair.

v0.9.0 adds the closed `compound_plus_zero.zp` and `compound_left_zero_congr.zp` lemmas using `ax_natp_plus`,
`plus_zero`, `unfold_pred`, `mp`, and `deduct`. The new
`plus_assoc_zero.zp` component composes the two sides with equality transitivity,
and `plus_assoc_succ.zp` supplies the successor case from an induction hypothesis. It also adds the sort-checked `natp` addition closure schema, the prerequisite
for applying arithmetic lemmas to compound sums.

v0.10.0 adds the dual quantifier and the first non-equality relations:

- `∃ : (Nat → Prop) → Prop`, the introduction axiom
  `ax_ex_intro(p, x) : p x → ∃p`, and the primitive elimination rule
  `ex_elim(p, x, q, @∃p, @(p x → q)) : q`, which reuses the `forall_intro`
  eigenparameter checks.
- `ax_iff_intro(p, q) : (p → q) → (q → p) → (p = q)` and the
  `iff_intro(@p→q, @q→p)` macro, completing propositional equivalence.
- Primitive `≤` / `<` relations with ten Peano order axioms
  (reflexivity, zero, successor, transitivity, antisymmetry, successor
  congruence/reflection, the strict/weak bridge, and `¬(x < 0)`).
- Zero-cost surface sugar `(a b ≥) ↦ (b a ≤)`, `(a b >) ↦ (b a <)` and
  `(p q ↔) ↦ (p q =)`; no new kernel constants back them.

v0.11.0 adds the truncated-subtraction and disjunction layer described above.
The remaining usability objective is reusable theorem-library organization with
parameterized aliases, and the remaining arithmetic/order lemmas
(commutativity, distributivity, `a-b=0 ↔ a≤b`, `(a-b)-c = a-(b+c)`, trichotomy).

The project's core design remains unchanged:

- Hilbert-style proofs, not Gentzen contexts or tactic state;
- flat SSA-style proof traces;
- RPN application trees as the canonical representation;
- no explicit `term`/`unop`/`binop` tags;
- no bound-variable syntax in the kernel;
- a small opaque theorem kernel with all user-facing tooling outside the trust
  boundary.

## Baseline: Complete

The Rust baseline is complete and frozen. Its evidence is:

```text
cargo test
cargo run -q -- check examples/plus_0_0.zp
cargo run -q -- check examples/one_plus_0.zp
```

The baseline provides:

- an opaque `Thm` that safe code outside `zeta-core` cannot construct;
- deterministic, fail-stop flat proof scripts;
- hash-consed RPN application trees;
- `mp`, `rewrite`, `rewrite_at` and the initial combinator/Peano axiom set;
- CLI, JSON traces and regression coverage.

No new baseline work is required. Changes to these guarantees require an
explicit specification update.

## Milestone 1: Universal Identity

Prove:

```text
∀n. natp n → natp n
```

Canonical AST:

```text
P_id = (→ natp natp Φ)
Goal1 = (P_id ∀)
```

Status: **checked** in `examples/universal_identity.zp`.  The proof validates
instantiation, combinators and universal generalization.

## Milestone 2: Right Identity of Addition

Prove:

```text
∀n. natp n → n + 0 = n
```

Canonical AST:

```text
G = (+ 0 C)                 -- λn. n + 0
A = (= G I Φ)               -- λn. G n = I n
P = (→ natp A Φ)            -- λn. natp n → n + 0 = n
Goal2 = (P ∀)
```

Status: **checked** in `examples/plus_zero_universal.zp` (macro form) and
`examples/plus_zero_universal_primitive.zp` (primitive twin).  A test asserts
that both traces are identical.

## Milestone 3: Left Identity of Addition

Prove:

```text
∀n. natp n → 0 + n = n
```

Unlike M1 and M2, this theorem is **not** an axiom instance.  The proof needs a
genuine induction: the base case is `0 + 0 = 0`, and the step must use the
induction hypothesis `0 + n = n` to rewrite the successor case.  A proof of an
implication such as

```text
natp n → (p n → p (succ n))
```

therefore requires a deduction rule.  The milestone adds it.

### Canonical AST

```text
zp          = (0 +)                         -- λn. 0 + n
p           = (= zp I Φ)                    -- λn. 0 + n = n
step_body   = (→ p (B p succ) Φ)            -- λn. p n → p (succ n)
step_pred   = (→ natp step_body Φ)          -- λn. natp n → (p n → p (succ n))
target_pred = (→ natp p Φ)                  -- λn. natp n → p n
Goal3       = (target_pred ∀)
```

The display layer renders `Goal3` as `∀n. natp n → 0 + n = n`; the RPN tree is
authoritative.

### Required capabilities

- a recursive equation for the successor argument of `+`:

  ```text
  ax_plus_succ(x, y) : natp x → natp y → x + succ y = succ (x + y)
  ```

  The instance at `x = 0` is the user-facing left-zero rule
  `0 + succ y = succ (0 + y)`; the base rule `0 + 0 = 0` is derived from the
  existing `ax_plus_0` and `natp 0`.
- an explicit, immutable hypothesis set on every derivation node
  (`Γ ⊢ P`), with `assume(P)`, `deduct(d, H)` and `close(d)`;
- the eigenvariable condition of `forall_intro` extended to hypotheses:
  `x ∉ Γ`;
- an executable proof that instantiates `ax_nat_ind(p)`, proves `p 0` and the
  quantified step, and closes the induction;
- trace output that exposes which steps are open and which hypotheses they
  carry.

### Non-negotiable design constraints

- no mutable context, goal stack or tactic state; `Γ` is immutable data on a
  node;
- the proof remains a flat SSA-style dependency DAG;
- `close` is the only way to obtain a closed theorem; a script whose final
  derivation is open is rejected;
- no new `term`/`unop`/`binop` tags and no binder syntax in the kernel.

### Acceptance criteria

- `examples/zero_plus_universal.zp` checks `Goal3` in a flat script;
- the proof contains the derived base equation `0 + 0 = 0`, the successor
  recursion instance `0 + succ x = succ (0 + x)`, both assumptions
  `natp x` / `p x`, both `deduct` steps, and the final `ax_nat_ind` application;
- the final derivation has `Γ = ∅`;
- deliberately malformed uses are rejected:
  - closing an open derivation,
  - discharging a hypothesis that was never assumed,
  - generalizing over a parameter that occurs in an open hypothesis,
  - applying the successor-recursion axiom at an ill-sorted term;
- `nat_ind(p, @base, @step)` is an untrusted macro that expands to exactly
  `ax_nat_ind(p); mp(@base, @ind); mp(@step, @base_imp)`; a test compares its
  trace with the primitive proof;
- the JSON trace reports the hypothesis set of every step.

## Tooling Milestone: Lambda and Bracket Abstraction

The kernel still has no binder syntax.  The surface language now accepts

```text
λx. body
```

and elaborates it with bracket abstraction:

```text
[x] x          = I
[x] M          = K M                       if x ∉ M
[x] (M N)      = C ([x] M) N               if x ∈ M, x ∉ N
[x] (M N)      = B M ([x] N)               if x ∉ M, x ∈ N
[x] (M N)      = S ([x] M) ([x] N)       if x ∈ M, x ∈ N
```

η-reduction (`B M I = M`) is applied when a read-only sort query shows that
`M` is a function, so `λn. natp n` becomes `natp`; an ill-typed `λx. 0 x` keeps
`B 0 I` and is rejected by the sort gate.

The derived macros are proof-producing normalizers:

```text
unfold_pred(@thm, p, x)   p x  ⟹  combinator normal form
fold_pred(@thm, p, x)     combinator normal form  ⟹  p x
```

They expand to primitive `ax_*` / `rewrite_at` / `rewrite` calls. The kernel
provides the checked S equation alongside I/K/B/C/Φ.

### Acceptance criteria

- `λn. ((0 n +) n =)` elaborates to `(= (0 +) I Φ)`;
- the short M3 example checks `∀n. natp n → 0 + n = n` and has the same
  conclusion as the hand-expanded M3 example;
- the normalizer handles the `Φ`/`C`/`I` chain of `P0 0` and the
  `Φ`/`B`/`I` chain of `step_pred x`;
- `unfold_pred` / `fold_pred` are exposed in the rule table and parser;
- Nat-valued duplication (`λn. n + n = n`) is accepted; tests cover Prop and
  function sorts, nested binders, read-only Φ optimization and S prefix traces;
- all tests and `cargo clippy --all-targets` pass.

## Required Work Between Milestones

### A. Signature validation

Complete.  `crates/zeta-core/src/sort.rs` reconstructs the fixed signatures and
rejects `natp (natp 0)`, `succ (natp 0)` and other ill-sorted instances without
adding AST tags.  Failed checks roll their sort bindings back.

### B. Hilbert deduction / generalization

Complete in v0.3.0:

- `assume(P)` introduces `{P} ⊢ P`;
- `mp`, `rewrite` and `rewrite_at` union the hypothesis sets of their premises;
- `forall_intro` requires the eigenparameter to be absent from both the
  predicate and every undischarged hypothesis;
- `deduct(d, H)` removes `H` and returns `H → P`;
- `close(d)` accepts only `Γ = ∅`;
- the executor rejects a script whose final step is open.

The artifact stays flat.  There is no implicit context and no mutable state.

### C. Derived-rule layer

`instantiate_mp`, `unfold_phi`, `unfold_i`, `exfalso`, `deduct_mp`,
`rewrite_then_mp`, `nat_ind`, `unfold_pred` and `fold_pred` live in
`crates/zeta-syntax/src/macros.rs`.  Each expands to primitive kernel
calls and is tested against the hand-expanded proof.

## Non-Goals for This Phase

- Lean, Coq or Metamath import/export;
- a complete first-order logic library;
- ZFC or dependent type theory;
- RL training or beam search;
- parallel proof checking;
- aggressive proof compression;
- classical double-negation elimination or excluded middle;
- additional combinators beyond `I`, `K`, `B`, `C`, `S`, `Φ`.

## Definition of Done

The current phase is complete only when:

1. all three target theorems have checked proof examples;
2. all proof steps are represented as flat named dependencies;
3. malformed terms and malformed deductions covered by tests are rejected;
4. the trust document matches the implementation, including the hypothesis-set
   representation;
5. `cargo test` passes and all CLI examples pass from a clean build;
6. λ/bracket abstraction and `unfold_pred` / `fold_pred` have checked examples
   and tests, and their limitations are documented;
7. the next extension point is documented as a separate task rather than hidden
   in the milestone proof.

## Status (v0.15.0)

All Definition-of-Done items above are met:

1. `examples/universal_identity.zp`,
   `examples/plus_zero_universal.zp` (+ primitive twin) and
   `examples/zero_plus_universal.zp` check their targets.  The induction
   example is 52 expanded steps and ends with `Γ = ∅`.  The lambda + macro
   version `examples/zero_plus_universal_short.zp` checks the same theorem in
   18 source / 47 primitive steps.
2. The M3 proof is a flat trace: `assume` steps introduce hypotheses, `deduct`
   steps discharge them, and `forall_intro` sees only closed derivations.
3. The new error kinds `NotAHypothesis` and `OpenDerivation` are exercised by
   kernel and script tests.  `forall_intro` rejects an eigenparameter that
   occurs in an open hypothesis.
4. `docs/trust.md` and `docs/design.md` describe the implemented deduction
   layer, the successor-recursion axiom, bracket abstraction and the predicate
   normalizer macros.
5. `cargo test` passes (242 tests, including the doctest) at default stack size.
   The 2,000-level display test and its quantified variant pass without an
   enlarged-stack workaround. `cargo clippy --all-targets` is clean, and
   `zetaprover check examples/zero_plus_universal.zp` /
   `examples/zero_plus_universal_short.zp` print
   `∀n. (natp(n) → ((0 + n) = n))`.
6. λ/bracket abstraction and `unfold_pred` / `fold_pred` are exercised end to
   end in `examples/zero_plus_universal_short.zp`.  Regressions cover
   prefix redexes with extra spine arguments (`congr`), type-safe η, and
   same-named free atoms, fresh function heads, nested lambdas and S duplication.
7. The next extension points (filling the theorem library, a library index and
   dependency query, proof compression, parallel checking, a cross-run proof
   certificate) are separate roadmap items.

The milestone status is kept in sync with `SPEC.md`, `README.md`,
`docs/design.md` and `docs/trust.md`.
