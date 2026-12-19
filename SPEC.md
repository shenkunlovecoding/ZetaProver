# ZetaProver Specification

**Status:** Rust prototype specification, **v0.23.0 (implemented ZFC Z0–Z5; ZF/ZFC axiom lists complete; independent set catalog/index released; PA-Core 1.0 released)**.
ZFC Z0 adds theory-scoped individual domains (`Nat` in PA, `Set` in ZF/ZFC) and
membership `∈`; ZFC Z1 adds extensionality, empty set and pairing; ZFC Z2 adds
separation and replacement with a trusted first-order mode checker; ZFC Z3 adds
union, power set, infinity and foundation plus the omega/induction library; ZFC
Z4 adds the ZFC-only choice axiom, ordered pairs/cartesian products/functions,
Cantor's theorem in ZF and tagged-fiber choice functions; ZFC Z5 adds the
generated independent set catalog and theorem index with fixed-axiom evidence.

| milestone | status | artifact |
|-----------|--------|----------|
| baseline | complete and frozen | `cargo test`, `examples/plus_0_0.zp`, `examples/one_plus_0.zp` |
| M1 `∀n. natp n → natp n` | checked | `examples/universal_identity.zp` |
| M2 `∀n. natp n → n + 0 = n` | checked | `examples/plus_zero_universal.zp` (and the primitive twin) |
| M3 `∀n. natp n → 0 + n = n` | checked | `examples/zero_plus_universal.zp` |
| λ + bracket abstraction + predicate macros | implemented (untrusted elaboration) | `examples/zero_plus_universal_short.zp`, §4.1 |
| False / defined negation / ex falso | implemented | `examples/not_false.zp`, `examples/double_negation_intro.zp` |
| deduction / implication introduction | implemented with explicit hypothesis sets | §8, `docs/design.md` |
| Universal addition associativity | checked by induction and generalization | `examples/plus_assoc_universal.zp`, `examples/plus_assoc_instantiated.zp` |
| existential quantifier | implemented (`ax_ex_intro` + `ex_elim`) | `examples/exists_zero.zp`, `examples/exists_elim.zp` |
| equivalence introduction | implemented (`ax_iff_intro` + `iff_intro`) | `examples/iff_intro.zp` |
| primitive order `≤` / `<` | implemented with Peano axioms | `examples/order_basics.zp`, `examples/order_sugar.zp` |
| truncated subtraction `-` | implemented with recursion axioms | `examples/sub_basics.zp`, `examples/sub_add.zp`, `examples/le_exists_add.zp` |
| multiplication `*` | implemented with Peano recursion axioms | `examples/mul_one.zp`, `examples/mul_two.zp`, `examples/zero_mul.zp` |
| classical opt-in (`ax_lem`) | implemented as one axiom plus a `classical` file declaration | `examples/classical_dne.zp`, `examples/classical_use.zp` |
| disjunction `∨` | implemented with intro/elim axioms | `examples/nat_cases.zp` |
| function congruence / weakening | implemented (`congr_fun`, `ax_imp_1`, `weaken`) | `examples/or_basics.zp` |
| addition monotonicity / cancellation | implemented | `examples/order_more.zp` |
| Nat closure for `+` | implemented | `Kernel::ax_natp_plus` |
| Peano successor separation | implemented | `examples/succ_separation.zp` |
| checked library imports | implemented (multi-theorem exports, scoped parameters, import-time substitution, per-run replay cache) | `examples/library_use.zp`, `examples/library_param_use.zp` |
| `exfalso` / `deduct_mp` / `deduct2` / `iff_intro` source macros | implemented with primitive traces | `crates/zeta-syntax/src/macros.rs` |
| PA-Core 1.0 theorem library | 123 modules, 145 closed exports, 118 client proofs | `library/`, `library/catalog.json`, `docs/pa-core.md` |
| ZFC Z0 theory switch | implemented: `Theory::{Pa,Zf,Zfc}`, `Ty::Set`, `∈`, `theory pa\|zf\|zfc`, Set-domain quantifiers, import permissions | `examples/set/*.zp`, `crates/zeta-core/tests/set_theory.rs` |
| ZFC Z1 set axioms and library | implemented: `ax_ext`, `ax_empty`, `ax_pair`; empty/pair/singleton/subset theorems; importing clients | `library/set/`, `examples/set/`, `crates/zeta-core/tests/set_axioms.rs` |
| ZFC Z2 separation/replacement mode checker | implemented: `ax_sep`, `ax_repl`; trusted whitelist/head-reduction checker; intersection, Russell and singleton-image proofs | `crates/zeta-core/src/mode.rs`, `crates/zeta-core/tests/separation_replacement.rs`, `library/set/` |
| ZFC Z3 remaining ZF axioms | implemented: `ax_union`, `ax_power`, `ax_infinity`, `ax_foundation`; union/power/foundation/infinity/omega/induction proofs | `crates/zeta-core/tests/zf_axioms.rs`, `crates/zeta-syntax/tests/z3_axioms.rs`, `library/set/` |
| ZFC Z4 choice and ZF/ZFC split | implemented: `ax_choice` ZFC-only; ordered pairs, Cartesian products, relations/functions/surjections, ZF Cantor theorem, tagged-fiber choice functions | `crates/zeta-core/tests/choice.rs`, `crates/zeta-syntax/tests/z4_choice.rs`, `library/set/` |
| ZFC Z5 set catalog and release | implemented: independent `library/set/catalog.json`, generated theorem index, fixed-axiom positive/negative evidence, module/export/client coverage verifier | `tools/build_set_catalog.py`, `tools/verify_set_catalog.py`, `docs/set-library.md` |

The v0.23.0 implementation covers the v0.16.0 core plus ZFC Z0 (theory
declarations, theory-scoped quantifier domains, membership `∈`, set-mode
restriction of PA vocabulary/`Φ`, import theory permissions and cache keys, and
set-script JSON `theory`/`used_axioms`), ZFC Z1 (fixed-template `ax_ext`,
`ax_empty`, `ax_pair`), ZFC Z2 (mode-checked `ax_sep`/`ax_repl`), ZFC Z3
(`ax_union`, `ax_power`, `ax_infinity`, `ax_foundation` with the omega/induction
library), ZFC Z4 (`ax_choice` only in ZFC, ordered pairs/Cartesian
products/functions, ZF Cantor theorem and tagged-fiber choice functions) and ZFC
Z5 (the generated independent set catalog/theorem index with fixed-axiom
positive/negative evidence and client/module coverage).  It
covers the trusted core, the sort gate, universal
generalization and existential elimination, Hilbert deduction, all three M
milestones, λ/bracket abstraction, the `unfold_pred` / `fold_pred` derived
macros, primitive falsity and defined negation, Peano successor separation,
`natp` addition closure, checked same-kernel lemma imports, propositional
extensionality, the primitive `≤` / `<` order relations, and the PA-Core 1.0
theorem library.

This document describes the intended calculus and the current implementation boundary. The proof targets are:

```text
∀n. natp n → natp n
∀n. natp n → n + 0 = n
∀n. natp n → 0 + n = n
```

The acceptance criteria for these targets live in [GOAL.md](GOAL.md).

## 1. Design Commitments

ZetaProver is a formal prover designed for machine-generated proofs.

- **Hilbert-style:** proofs are explicit applications of axioms and inference rules.
- **Anti-Gentzen:** no tactic state, mutable goal stack, or mandatory local context.
- **Flat traces:** a proof is a sequential SSA-like dependency DAG.
- **AST first:** propositions are terms, not text requiring `$f` grammar declarations.
- **RPN wire format:** application arguments precede their atomic head.
- **No binder syntax in kernel terms:** universal predicates are represented point-free with combinators; a surface `λx. body` is bracket-abstracted away.
- **Small trusted core:** parsing, display, scripts and CLI are untrusted clients of `zeta-core`.

The project optimizes for deterministic checking, local errors, explicit dependencies and machine generation. Human-readable notation is a display layer, not the authoritative proof representation.

## 2. Current Rust Architecture

```text
crates/zeta-core/      trusted term arena, sort checker, opaque Thm, rules and axiom schemas
crates/zeta-syntax/    untrusted term/script parser, display and executor
crates/zeta-cli/       untrusted command-line interface and reports
examples/              proof scripts
```

`zeta-core` has no external dependencies, no I/O, no threads and forbids `unsafe`. `Thm` has private fields and no public constructor. A theorem can only be returned by a kernel axiom or by an inference rule consuming earlier theorems. The kernel tags theorem values with a kernel-instance id and terms with an arena id.

This closes the original Erlang prototype's forgeable `['⊦', P]` representation. The old five-line Erlang `verify(Theorem, Proof)` is historical motivation, not the Rust implementation contract.

## 3. Terms and RPN AST

A term is either an atom or an application with an atomic head:

```text
Atom(name)
App(head_atom, [arg1, ..., argN])
```

Applications are curried and canonicalized by extending the head's argument spine:

```text
f(x)(y) = f(x, y)
```

The arena hash-conses terms, so structurally equal terms have the same `TermId`. The canonical textual representation is postfix/RPN:

```text
0                         atom
(0 0 +)                   0 + 0
((0 0 +) 0 =)            (0 + 0) = 0
(0 succ)                  succ 0
```

The final item in an application is its head; preceding items are arguments. Parentheses delimit an application tree. This is an AST surface format, not a Forth-style mutable stack language.

There are no `term`, `unop` or `binop` tags. Construction produces an AST directly. Sort discipline is checked by signatures rather than encoded as syntax wrappers.

## 3.1 Falsity and negation

`False` is a reserved atom with fixed sort `Prop`. The primitive axiom schema
`ax_false_elim(P)` accepts one proposition and returns `False → P`; ill-sorted
instances fail transactionally. False is not an admissible eigenparameter.

The surface unary function `¬` denotes `(→ False C)`. Saturated `(P ¬)` and
applications of a named alias of this function elaborate directly to `(P False →)`.
RPN output contains only the primitive implication/combinator vocabulary.
Display renders implications whose consequent is False as `¬P`.

Contradiction elimination is existing `mp(@p, @not_p)`, negation introduction
is `deduct(@contradiction, P)`, and ex falso applies the schema by `mp`.
Hypothesis union and discharge, and the final closure rule, are unchanged.  No
classical negation elimination follows from the constructive rules; the opt-in
classical layer (§5) adds excluded middle as a single axiom. The two closed examples are `¬False` and
`P → ¬¬P`, in 2 and 5 primitive steps respectively.

## 4. Propositions and Point-Free Quantification

There is no separate proposition datatype. The conventional proposition heads are:

```text
(a b =)       equality
(p q →)       implication
(p ∀)         universal quantification
```

A universal theorem is represented as `∀ P`, where `P` is a predicate term. It does not contain a bound variable. The display layer may print `∀n. P n`, but the kernel stores the combinator expression for `P`.

The primitive combinators are:

```text
I x         = x
K x y       = x
B f g x     = f (g x)
C f x y     = f y x
S f g x     = f x (g x)
Φ f g h x   = f (g x) (h x)
```

`Φ` is the APL-style fork used to construct predicates without naming or binding variables.

For the identity milestone:

```text
P_id  = (→ natp natp Φ)          -- Φ(→, natp, natp)
Goal1 = (P_id ∀)                -- ((→ natp natp Φ) ∀)
```

This displays as `∀n. natp n → natp n`.

> **Notation correction.**  Earlier drafts wrote the predicate as
> `(→ natp natp I Φ)`.  As an RPN tree that is `Φ(→, natp, natp, I)`, i.e. the
> instance `P_id I`, which unfolds to the ill-sorted `natp I → natp I` and is
> not itself a predicate.  The canonical well-sorted target of the prose is the
> one above; `examples/universal_identity.zp` checks it.

For the addition milestone:

```text
G     = (+ 0 C)                 -- λn. n + 0
A     = (= G I Φ)               -- λn. G n = I n
P_add = (→ natp A Φ)            -- λn. natp n → n + 0 = n
Goal2 = (P_add ∀)
```

This displays as `∀n. natp n → n + 0 = n`. The display notation is explanatory only. RPN AST equality is authoritative.

For the left-identity induction milestone:

```text
zp          = (0 +)              -- λn. 0 + n
p           = (= zp I Φ)         -- λn. 0 + n = n
step_body   = (→ p (B p succ) Φ) -- λn. p n → p (succ n)
step_pred   = (→ natp step_body Φ)
target_pred = (→ natp p Φ)
Goal3       = (target_pred ∀)
```

This displays as `∀n. natp n → 0 + n = n`.

### 4.1 Lambda surface syntax and bracket abstraction

The kernel has no binder syntax.  The surface language accepts

```text
λx. body
```

and elaborates it with standard bracket abstraction:

```text
[x] x          = I
[x] M          = K M                       if x ∉ M
[x] (M N)      = C ([x] M) N               if x ∈ M, x ∉ N
[x] (M N)      = B M ([x] N)               if x ∉ M, x ∈ N
[x] (M N)      = S ([x] M) ([x] N)       if x ∈ M, x ∈ N
```

The elaborator also η-reduces `B M I` to `M`, but only after a read-only
kernel sort query confirms that `M` has an arrow sort.  Otherwise the explicit
`B M I` is kept so the sort gate can reject an ill-typed application such as
`λx. 0 x`.  For example

```text
λn. ((0 n +) n =)   ⟹   Φ(=, (+ 0), I)   = (= (0 +) I Φ)
```

This is untrusted elaboration: it only constructs terms, and the kernel's sort
gate checks the resulting propositions.  Bound variables are renamed to
**unregistered** atoms (`x#n`), which are distinct `AtomId`s even from a free
atom with the same textual name; `Kernel::fresh_atom` makes the placeholder
unreachable by name lookup, so a programmatic `TermExpr::Atom("x#n")` cannot
capture it.

`S` has signature `(A → B → C) → (A → B) → A → C` and equation
`S f g x = f x (g x)`. The general abstraction rule supports duplication at
Nat, Prop and function sorts. The optimized Φ fork is used only when read-only
inference proves the body is Prop and the bound parameter is Nat; unknown or
incompatible sorts use S. The query restores all sort bindings on every path.
`Kernel::atom_term` recovers application heads without a name lookup, preserving
fresh atom identity across function-position occurrences and nested binders.
The output is still checked to contain no bound atom.

`examples/double_reflexivity.zp` proves `∀n. n + n = n + n`. Tests also cover
Prop-valued duplication, function arguments, nested lambdas, ill-sorted
self-application, and primitive S normalization with extra spine arguments.

## 5. Proof Trace Format

A proof is a flat sequence of named steps. Each step references only earlier steps or previously defined terms:

```text
term P = (→ natp natp Φ)

phi = ax_Phi(→, natp, natp, x)
...
goal = forall_intro($P, x, @px)
check ($P ∀)
```

A script may declare at most one top-of-file directive:

```text
classical
```

Without it the file is treated as constructive: calling `ax_lem` or importing a
proof that depends on classical axioms is an execution error.  The declaration
must be the first statement of the file; blank lines and comments may precede
it.  The gate is a policy enforced by the (untrusted) executor - the kernel
only sort-checks the axiom - and classicality is propagated transitively through
imports, so a constructive file cannot silently acquire a classical dependency.
A file that *declares* `classical` but uses no classical axiom stays importable
from constructive files.

The current script language also supports:

```text
import NAME = "relative/path.zp"
import NAME = "relative/path.zp" (param := term, ...)
```

An import replays the referenced script in the same kernel, requires a closed
final derivation, and prefixes its primitive trace as `NAME::...`.  A file is a
library module, so one import exposes all of its named content:

| reference | meaning |
|-----------|---------|
| `@NAME` | the file's final (closed) theorem |
| `@NAME::step` | every named step of the file, including open derivations |
| `@NAME::nested` | a nested import's conclusion, recursively qualified |
| `$NAME::term` | public `term` definitions; `private term` is local |
| `$NAME::param` | the file's parameter atom, see below |

Imported aliases may occur inside local definitions; see [definition ordering](docs/m0-definitions.md).
The [M1 library](docs/foundation-library.md) supplies `Ball`, `Bex`,
`ExUnique` and `BexUnique` in `library/foundation/bounded/defs.zp`.
Bounded operators take the set then the predicate; `ExUnique` takes only a
predicate. These aliases do not extend the grammar or change quantifier sorts.

The [math catalogs](docs/math.md) use ordinary ZF scripts. `Union(a,b,u)`
and analogous M2 predicates specify an output object `u`; they do not add
function constants. Use `witness` only on the corresponding existence theorem.
M3 represents maps by sets of Kuratowski pairs; a named codomain is part of
the function predicate, not stored as a separate field of the graph.
`specialize(@thm, arg, ...)` consumes one or more arguments, terms by `inst`
and proof references by `mp`, in order. `witness(@exists, x)` opens an instance;
`finish_witness(@exists, x, @body)` discharges it and eliminates the existential
subject to kernel freshness. See [expansions](docs/m0-macros.md).

A free atom of an imported file is *private to that import*: it is interned as a
distinct kernel atom displayed as `param@NAME`, so importing a lemma cannot pin
the importer's atoms of the same spelling.  The caller's addressable spelling is
`$NAME::param`; the `@` form is display only.  A `(param := term)` binding
elaborates `term` in the importing scope and replays the file with that
substitution, which is how a schema file is instantiated without a
hand-written specialization file.  A binding that matches no free parameter, or
that names a reserved constant, is rejected.

Within one root check the replay key includes the canonical parent directory,
file name, exact source text, substitutions, theory and classical permissions.
Reused steps are still listed in the trace, with an `import/cached/` rule
prefix.  The cache is per process - imports are source replay, never a
serialized theorem - and the imported file's final derivation must still be
closed even though its intermediate open steps are exported.

Paths are resolved relative to the importing file; nested imports are capped at
32 levels.  `import` declarations execute before the steps of their file
regardless of line order, and `term` definitions are elaborated before the
imports.


```text
term NAME = TERM
NAME = RULE(...)
check TERM
```

`TERM` may contain `λx. body`; it is bracket-abstracted before interning.
A bound `≥` or `>` shadows the corresponding binary syntax sugar. A `$name`
reference inserts its already elaborated term and does not rebind its free
parameters under a later lambda. The source helpers `exists_intro`,
`assume_exists`, `unfold_exists`, `deduct_hyp`, and `ex_elim_infer` reuse exact
predicate/hypothesis terms while expanding to ordinary primitive kernel calls;
they add no conversion rule and do not relax eigenparameter checks. The derived
rules `unfold_pred(@thm, p, x)` and `fold_pred(@thm, p, x)` move between `p x`
and its combinator normal form; they expand to primitive `ax_*` / `rewrite_at` /
`rewrite` steps.

Deduction is written in the same flat style.  A step introduced by `assume`
carries an explicit hypothesis set; `deduct` removes one hypothesis and wraps
the conclusion in an implication:

```text
h = assume($natp_x)                 # {natp x} ⊢ natp x
...
step = deduct(@proof, $natp_x)      # Γ ⊢ natp x → P
```

The executor records the hypothesis set of every step. `deduct_mp` is only a
source convenience: its trace contains a normal `mp` followed by `deduct`.  A script is accepted
only if its final derivation is closed (`Γ = ∅`); an open final step is a
fail-stop error, just like a failed kernel rule.

Term references use `$name`; theorem-step references use `@name`. Execution is sequential and fail-stop. A failed run reports the source line, step name, kernel error and number of completed steps. `check` also verifies that the asserted term is a well-sorted proposition. If RPN differs, it may compare structurally matching formulas by opening corresponding nested `∀`/`∃` predicates at the same fresh parameters; the two terms must have exactly the same free-parameter identity set, so a term alias cannot masquerade as a captured lambda variable.

Proof traces must remain explicit and flat. Derived-rule macros may shorten source scripts only if they expand to primitive kernel steps and preserve the same checked theorem. The executor records the expanded primitive steps (`name#1`, `name#2`, …) in the trace and binds `@name` to the last one, so a macro-using proof has exactly the same checked trace as its hand-expanded twin.

## 6. Trusted Kernel Rules

Current primitive inference rules:

```text
mp(@P, @P_implies_Q)                    Γ₁ ∪ Γ₂ ⊢ Q
congr(@a_eq_b, x)                        Γ ⊢ a x = b x
congr_fun(@a_eq_b, f)                    Γ ⊢ f a = f b
rewrite(@a_eq_b, @phi_a)                 Γ₁ ∪ Γ₂ ⊢ phi_b
rewrite_at(@a_eq_b, @phi_a, path)        Γ₁ ∪ Γ₂ ⊢ phi_b at path
forall_intro(p, x, @p_x)                 Γ ⊢ ∀p
ex_elim(p, x, q, @∃p, @p_x_imp_q)        Γ₁ ∪ Γ₂ ⊢ q
assume(P)                                {P} ⊢ P
deduct(@d, H)                            Γ \ {H} ⊢ H → P
close(d)                                 Thm, only when Γ = ∅
```

Every derivation node carries an immutable hypothesis set `Γ`.  `mp` requires
exact syntactic identity of the antecedent.  `congr` is application
congruence: if `a = b` is proved, then `a x = b x` follows; the conclusion is
sort-checked, so applying a non-function is rejected.  `forall_intro` requires `x` to be
a non-reserved parameter atom, requires the premise to be exactly `p x`,
requires `x` not to occur in `p` (the predicate eigenparameter condition), and
requires `x` not to occur in any hypothesis in `Γ`.  Its conclusion is
sort-checked, which forces `p : D → Prop`, and the kernel explicitly constrains
`x : D` (`D = Nat` in PA, `Set` in ZF/ZFC) in one transaction with that check.

`ex_elim` is the dual elimination rule.  Given `∃p` and `p x → q`, it concludes
`q`; it requires `x` to be a non-reserved atom, the first premise to be exactly
`∃p`, the second to be exactly `p x → q`, and `x` not to occur in `p`, in `q`,
or in `Γ₁ ∪ Γ₂`.  It shares the eigenparameter predicate/hypothesis checks with
`forall_intro` (`ensure_absent_from_term` / `ensure_absent_from_hyps`).

`assume` sort-checks and records a temporary hypothesis.  `deduct` requires `H`
to be present in the node's hypothesis set and removes exactly that one
occurrence.  `close` is the only gate that turns a derivation into a closed
`Thm`; a non-empty `Γ` is rejected with `OpenDerivation`.

Every theorem-producing rule re-checks the sort of its conclusion; see §7. `rewrite` applies a proved equality to the first occurrence in deterministic root-first, left-to-right (pre-order) order; `rewrite_at` applies it at an explicit argument path. Neither rewrite rule performs reduction, normalization, unification or theorem search; their traversal is purely syntactic.

Current axiom schemas:

```text
ax_false_elim(p)     ⊢ False → p
ax_eq_refl(a)        ⊢ a = a
ax_eq_sym(a, b)      ⊢ (a = b) → (b = a)
ax_eq_trans(a,b,c)   ⊢ (a = b) → (b = c) → (a = c)
ax_iff_left(p,q)     ⊢ (p = q) → (p → q)
ax_iff_right(p,q)    ⊢ (p = q) → (q → p)
ax_iff_intro(p,q)    ⊢ (p → q) → (q → p) → (p = q)

ax_I(x)              ⊢ I x = x
ax_K(x,y)             ⊢ K x y = x
ax_B(f,g,x)           ⊢ B f g x = f (g x)
ax_C(f,x,y)           ⊢ C f x y = f y x
ax_S(f,g,x)           ⊢ S f g x = f x (g x)
ax_Phi(f,g,h,x)       ⊢ Φ f g h x = f (g x) (h x)

ax_natp_0()          ⊢ natp 0
ax_natp_succ()       ⊢ ∀x. natp x → natp (succ x)
ax_natp_plus(x,y)    ⊢ natp x → natp y → natp (x + y)
ax_plus_0()           ⊢ ∀x. natp x → x + 0 = x
ax_plus_succ(x,y)     ⊢ natp x → natp y → x + succ y = succ (x + y)
ax_mul_0(x)          ⊢ x * 0 = 0
ax_mul_succ(x,y)     ⊢ natp x → natp y → x * succ y = x + x * y
ax_natp_mul(x,y)     ⊢ natp x → natp y → natp (x * y)
ax_succ_ne_zero()      ⊢ (succ 0 = 0) → False
ax_succ_injective(x,y)  ⊢ (succ x = succ y) → x = y
ax_lem(p)             ⊢ p ∨ ¬p   (classical excluded middle; gated by `classical`)
ax_nat_ind(p)         ⊢ p 0 → (∀x. natp x → (p x → p (succ x))) → (∀x. natp x → p x)
ax_forall_inst(p,x)   ⊢ (∀p) → p x
ax_ex_intro(p,x)      ⊢ p x → ∃p
ax_imp_1(p,q)         ⊢ p → (q → p)

ax_sub_0(a)           ⊢ a - 0 = a
ax_sub_zero(b)        ⊢ 0 - b = 0
ax_sub_succ(a,b)      ⊢ succ a - succ b = a - b
ax_natp_sub(a,b)      ⊢ natp a → natp b → natp (a - b)
ax_natp_succ_inv(x)   ⊢ natp (succ x) → natp x
ax_natp_plus_inv(x,y) ⊢ natp (x + y) → natp x → natp y

ax_or_intro_left(p,q)  ⊢ p → (p ∨ q)
ax_or_intro_right(p,q) ⊢ q → (p ∨ q)
ax_or_elim(p,q,r)      ⊢ (p ∨ q) → (p → r) → (q → r) → r

ax_le_plus(x,y,z)          ⊢ x ≤ y → x + z ≤ y + z
ax_le_plus_cancel(x,y,z)   ⊢ x + z ≤ y + z → x ≤ y
ax_le_plus_left(x,y,z)     ⊢ x ≤ y → z + x ≤ z + y
ax_le_plus_cancel_left(x,y,z) ⊢ z + x ≤ z + y → x ≤ y

ax_le_refl(x)         ⊢ x ≤ x
ax_le_zero(x)         ⊢ 0 ≤ x
ax_le_succ(x)         ⊢ x ≤ succ x
ax_le_trans(x,y,z)    ⊢ x ≤ y → y ≤ z → x ≤ z
ax_le_antisym(x,y)    ⊢ x ≤ y → y ≤ x → x = y
ax_le_succ_congr(x,y) ⊢ x ≤ y → succ x ≤ succ y
ax_le_succ_reflect(x,y) ⊢ succ x ≤ succ y → x ≤ y
ax_lt_le_succ(x,y)    ⊢ x < y → succ x ≤ y
ax_le_succ_lt(x,y)    ⊢ succ x ≤ y → x < y
ax_not_lt_zero(x)     ⊢ x < 0 → False
```

`ax_plus_0` and `ax_plus_succ` are the two recursion equations of `+` on the
second argument.  The left-zero rules used by M3 are derived instances:
`0 + 0 = 0` follows from `ax_plus_0` at `0` and `natp 0`, and
`0 + succ y = succ (0 + y)` is `ax_plus_succ(0, y)` after discharging its two
`natp` guards.

`ax_natp_plus(x,y)` has shape `natp x → natp y → natp (x + y)` and is
used to keep compound arithmetic terms inside the Nat fragment.

`ax_mul_0` and `ax_mul_succ` are the two recursion equations of `*` on the
second argument.  The zero equation is unguarded, so `t * 0` can be rewritten
away before `natp t` is known; the successor equation is guarded on both
arguments, mirroring `ax_plus_succ`, and its right-hand side `x + x * y` stays
inside Nat through `ax_natp_plus`.  `ax_natp_mul(x,y)` is the matching closure
schema.  Checked instances: `a * 1 = a` (`examples/mul_one.zp`), `a * 2 = a + a`
reusing that lemma through the library import (`examples/mul_two.zp`), and
`0 * a = 0` by induction (`examples/zero_mul.zp`).

`ax_iff_intro(p,q)` is propositional extensionality: together with
`ax_iff_left`/`ax_iff_right` it makes `=` on propositions a complete
equivalence.  The untrusted `iff_intro(@p_imp_q, @q_imp_p)` macro expands to
`ax_iff_intro` plus two `mp` steps.  `↔` is surface sugar for `=`.

`≤` and `<` are primitive `Nat → Nat → Prop` constants.  The order axioms give
reflexivity, `0 ≤ x`, `x ≤ succ x`, transitivity, antisymmetry, successor
congruence/reflection, the strict/weak bridge `x < y ↔ succ x ≤ y`, and
`¬(x < 0)`.  `≥` and `>` are zero-cost surface sugar: `(a b ≥)` elaborates to
`(b a ≤)` and `(a b >)` to `(b a <)`; neither is a kernel constant.

The exact Rust signatures are authoritative for implementation. The executable
examples also instantiate a parameterized successor-injectivity schema at import
time (`examples/library_param_use.zp`, `examples/succ_cancel_imported.zp`) and
discharge its equality premise.

## 7. Signature Discipline

The AST remains untagged, and the intended signature environment is enforced at
the theorem-producing boundary by `zeta-core/src/sort.rs`:

```text
False   : Prop
0       : Nat
succ    : Nat → Nat
+       : Nat → Nat → Nat
*       : Nat → Nat → Nat
natp    : Nat → Prop
=       : A → A → Prop
→       : Prop → Prop → Prop
∀       : (D → Prop) → Prop     D = Nat in PA, Set in ZF/ZFC
∃       : (D → Prop) → Prop
∈       : Set → Set → Prop      built-in in ZF/ZFC; ordinary parameter in PA
≤       : Nat → Nat → Prop
<       : Nat → Nat → Prop
-       : Nat → Nat → Nat
∨       : Prop → Prop → Prop
I       : A → A
K       : A → B → A
B       : (B → C) → (A → B) → A → C
C       : (A → B → C) → B → A → C
S       : (A → B → C) → (A → B) → A → C
Φ       : (A → B → Prop) → (Nat → A) → (Nat → B) → Nat → Prop  (PA only)
```

The checker is first-order unification with an occurs check.  Polymorphic
constants (`=`, `I`, `K`, `B`, `C`, `S`, `Φ`) are instantiated with fresh variables
per occurrence; every other atom is a parameter with one persistent sort per
kernel.  A proposition is accepted only if it can be assigned sort `Prop`.

It rejects `natp (natp 0)` and `succ (natp 0)` without reintroducing AST tags.
Each kernel is fixed to one `Theory::{Pa,Zf,Zfc}`; in ZF/ZFC the PA arithmetic
constants and `Φ` are rejected by the sort gate (never treated as free
parameters), and set-theory quantifier signatures range over `Set`.
It is not a general type theory: there are no user-declared types and no
polymorphism beyond the fixed combinator schemas.  The design is recorded in
`docs/design.md`; the soundness argument is in `docs/trust.md`.

## 8. Universal Reasoning

Implemented:

1. **Admissible arbitrary arguments.**  Every non-reserved atom is a parameter:
   a schematic placeholder with one persistent sort per kernel.  No binder or
   substitution is introduced into the AST.
2. **Universal generalization.**  `forall_intro(p, x, @p_x)` packages `p x` into
   `∀p` when `x` is a non-reserved parameter atom, `x` does not occur in `p`
   (predicate eigenparameter condition), `x` does not occur in any undischarged
   hypothesis, `p : D → Prop`, and the kernel explicitly constrains `x : D`
   (`D = Nat` in PA, `Set` in ZF/ZFC) in one sort transaction with the final
   check.  Reserved constants are never generalized, so `natp 0` cannot become
   `∀n. natp n`.
3. **Discharging assumptions** into `H → P`.  Every derivation node carries an
   immutable hypothesis set `Γ`; `assume(P)` adds `P`, `mp`/`rewrite*` union
   the sets of their premises, `deduct(d, H)` removes `H`, and `close(d)`
   requires `Γ = ∅`.  No mutable context is involved.
4. **Flat artifact.**  Generalization and deduction consume finished
   derivations and return finished derivations; the trace remains a flat
   dependency DAG.
5. **Existential introduction and elimination.**  `ax_ex_intro(p, x)` proves
   `p x → ∃p` at any witness `x : D` (explicitly constrained to the current
   domain).  `ex_elim(p, x, q, @∃p, @(p x → q))` concludes
   `q` when `x` is a non-reserved atom of the current domain `D` that does not
   occur in `p`, in `q`, or in an open hypothesis.  The rule is the exact dual of `forall_intro` and shares
   its freshness helpers; it is primitive because the combinator-encoded
   predicate has no kernel normalizer to build the quantified premise from.

No mutable tactic context is introduced by any of this.  The representation is
`Thm { kernel, prop, hyps }`, where `hyps` is an index into an interned,
sorted, deduplicated hypothesis-set table owned by the kernel.  This keeps
`Thm` `Copy` while making it impossible to detach a conclusion from its
hypotheses.

## 9. Milestones

All three milestones are checked; the texts below state the results
and the acceptance evidence.

### M1: `∀n. natp n → natp n`

Purpose: validate universal representation, identity/fork unfolding and the minimal generalization path.

Implemented result (`examples/universal_identity.zp`, 8 steps):

```text
(P_id ∀)
where P_id = (→ natp natp Φ)
```

The proof derives `natp x → natp x` at the parameter `x`, unfolds `Φ` at `x`,
folds the implication back into `P_id x`, and applies `forall_intro`.  The
result is checked from a flat proof script and rendered in JSON, human-readable
form and canonical RPN.

### M2: `∀n. natp n → n + 0 = n`

Purpose: validate arithmetic axiom instantiation, point-free predicate construction, combinator rewriting and equality/MP composition.

Implemented result (`examples/plus_zero_universal.zp`, 21 expanded steps;
`examples/plus_zero_universal_primitive.zp` is the identical primitive trace):

```text
(P_add ∀)
where P_add = (→ natp (= (+ 0 C) I Φ) Φ)
```

The proof instantiates `ax_plus_0` at the parameter `x`, unfolds the whole
`Φ`/`A`/`C`/`I` chain down to `natp x → x + 0 = x`, folds it back into
`P_add x`, and generalizes over `x`.  A nonzero instance
(`succ 0 + 0 = succ 0`, `examples/one_plus_0.zp`) remains checked as a
regression test.

`ax_plus_0()` exposes the target formula as an axiom schema.  The milestone is
met by the proof pipeline: instantiation, unfolding, rewriting, MP and
generalization are all checked, and there is no final-goal shortcut.

### M3: `∀n. natp n → 0 + n = n`

Purpose: validate a genuine induction proof, the successor recursion equation
of addition and the Hilbert deduction layer.

Implemented result (`examples/zero_plus_universal.zp`, 52 expanded steps).
The lambda + macro form (`examples/zero_plus_universal_short.zp`) checks the
same proposition in 18 source / 47 primitive steps:

```text
((→ natp (= (0 +) I Φ) Φ) ∀)
```

The induction predicate is

```text
p = (= (0 +) I Φ)                 -- λn. 0 + n = n
```

and `ax_nat_ind(p)` yields

```text
p 0 → (∀x. natp x → (p x → p (succ x))) → (∀x. natp x → p x).
```

The base case derives `0 + 0 = 0` from `ax_plus_0` at `0` and `natp 0`, then
folds it into `p 0`.  The step case works at an arbitrary parameter `x`:

1. `assume(natp x)` and `assume(p x)` open a derivation with two hypotheses.
2. `p x` is unfolded to `0 + x = x`.
3. `ax_plus_succ(0, x)` gives `natp x → 0 + succ x = succ (0 + x)`;
   instantiating it at `natp x` and rewriting by the induction hypothesis gives
   `0 + succ x = succ x`.
4. The equation is folded back into `p (succ x)`.
5. `deduct` discharges `p x`, then `natp x`, producing the closed readable step
   `natp x → (p x → p (succ x))`.
6. The point-free `Φ`/`B` equations fold the readable step into
   `step_pred x`, and `forall_intro` generalizes over `x`.
7. `mp` with the induction axiom and the two premises yields the target.

The trace records the hypothesis set of every step.  The final derivation is
closed, and the executor rejects a script that ends with an open derivation.

### PA-Core 1.0 library

`library/` is the shipped arithmetic library: 123 modules under
`library/logic/` and `library/nat/{basic,add,order,sub,mul,induction}/`,
providing 145 closed exports.  The library is not a second mode of the checker;
a module is an ordinary script, and importing it replays and re-checks it in the
importer's kernel.

Statements use relativised quantifiers, `∀ᴺx. P := ∀x. natp x → P x` and
`∃ᴺx. P := ∃x. natp x ∧ P x`, so every witness carries its `natp` conjunct.
Schemas (induction, bounded search, least element, and the pure logic rules)
take predicates as import parameters, not as quantified values.

`library/catalog.json` is the machine-readable interface.  It is generated by
`tools/build_pa_catalog.py` from checker runs: each entry records the export's
exact proposition and RPN, its replay step count, the SHA-256 of the source and
of every recursively imported source, and the exact primitive dependency
footprint (node count and axiom set) of the export.  The `classical` flag is
derived from whether that footprint contains `ax_lem`, so the constructive and
classical parts of the library are separated by proof ancestry rather than by
naming convention.  `tools/verify_pa_catalog.py` replays every entry and
rejects any mismatch; `tools/replay_all.py` replays the whole checked corpus.

Coverage of the library plan's A0-A8 stages and the module-by-module statement
list are in `docs/pa-core.md` and the generated `docs/pa-library.md`.

## 10. Derived Rules and Automation

Derived rules are untrusted convenience layers. They must expand to primitive kernel calls and never construct `Thm` directly.

Implemented (`crates/zeta-syntax/src/macros.rs`):

```text
instantiate_mp(@∀p, p, x)             = ax_forall_inst(p, x); mp(@∀p, @inst)
unfold_phi(@t, f, g, h, x)            = ax_Phi(f, g, h, x); rewrite(@eq, @t)
unfold_i(@t, x)                       = ax_I(x); rewrite(@eq, @t)
exfalso(@false, P)                    = ax_false_elim(P); mp(@false, @elim)
deduct_mp(@premise, @imp, H)          = mp(@premise, @imp); deduct(@mp, H)
rewrite_then_mp(@eq, @premise, @imp)  = rewrite(@eq, @premise); mp(@rewritten, @imp)
nat_ind(p, @base, @step)              = ax_nat_ind(p); mp(@base, @ind); mp(@step, @ind2)
unfold_pred(@thm, p, x)               = normalize p x (ax_* + congr + rewrite_at); rewrite(@eq, @thm)
fold_pred(@thm, p, x)                 = normalize p x; ax_eq_sym; mp; rewrite(@normal_eq, @thm)
exists_intro(p, x, @p_x)             = fold_pred; ax_ex_intro; mp
assume_exists(@∃p, x)                = assume(p x) using the exact predicate from @∃p
unfold_exists(@p_x, @∃p, x)           = unfold_pred using the exact predicate from @∃p
deduct_hyp(@proof, @hyp_step)        = deduct using proposition(@hyp_step)
ex_elim_infer(x, q, @∃p, @body)      = ex_elim using the exact predicate from @∃p
generalize_as(p, x, @p_x)          = fold_pred(@p_x, p, x); forall_intro(p, x)
```

The executor records the expanded primitive steps in the trace.  Tests compare
macro proofs with their hand-expanded twins; the M2 example exists in both
forms, the M3 example is replayed with `nat_ind`, and the lambda + macro M3
example uses `unfold_pred` / `fold_pred` to prove the same theorem.  The
normalizer reduces combinator prefixes with extra spine arguments: from
`I f = f` it derives `I f x = f x` with `congr`, and likewise for `K/B/C/Φ`.
This is necessary because the flat spine has no subterm for the prefix.  A
redex is therefore never silently reported as a normal form.

Repeated proof subgraphs may be factored into lemmas or compressed using GVN. Compression must preserve the original dependency DAG and must not enlarge the trusted core.

v0.17.0 implements the value-numbering half: a derivation is keyed by its value `(prop, hyps)`, both already interned, and a repeated value reuses the already-checked derivation instead of re-checking it (`--gvn`).  A *session* (`zetaprover batch`) additionally shares parsed import sources across scripts but replays checked imports anew in each root frame; replay is deterministic because private parameter and binder atoms are canonical per module content digest.  Both are untrusted optimizations: they only reuse `Thm` values the kernel produced itself, and `tools/verify_session.py` pins that every script checks to the same theorem and trace size either way.

## 11. Trust and Limitations

Trusted:

- Rust compiler and standard library;
- `zeta-core` term interning, sort reconstruction and kernel rules;
- axiom meanings and intended-model assumptions.

Not trusted:

- parser, display, script executor and CLI;
- examples and user proof scripts;
- derived-rule/macros and future search tools.

The current kernel does claim:

- sort checking against the fixed signature environment (§7);
- universal generalization over admissible parameters (§8);
- Hilbert deduction with explicit immutable hypothesis sets (§8);
- application congruence (`congr`) and prefix combinator reduction (§6, §10);
- three checked quantified Peano milestones, including a genuine induction
  proof (§9);
- existential introduction / elimination with the shared eigenparameter
  discipline (`ax_ex_intro`, `ex_elim`);
- propositional extensionality (`ax_iff_intro`, `iff_intro`) and primitive
  `≤` / `<` order relations with their Peano axioms;
- truncated subtraction, disjunction, function congruence, weakening and
  addition monotonicity/cancellation;
- multiplication with `x * 0 = 0`, `x * succ y = x + x * y` and `natp` closure;
- an opt-in classical layer: the single axiom `ax_lem` (`p ∨ ¬p`), usable only
  in files that declare `classical` at the top;
- the PA-Core 1.0 library: order, addition, multiplication, truncated
  subtraction, induction schemas and an isolated classical layer;
- zero-cost surface sugar for `≥`, `>` and `↔`;
- untrusted λ elaboration / bracket abstraction and the `unfold_pred` /
  `fold_pred` normalizer macros (§4.1, §10);
- the `natp` addition closure and Peano successor separation schemas (§6);
- checked library imports: multi-theorem exports, private parameter scopes,
  import-time substitution and the per-run replay cache (§5);
- `exfalso` / `deduct_mp` / `deduct2` / `iff_intro` source macros that expand
  to primitive calls (§10);
- ZFC Z0 theory scoping: `Theory::{Pa,Zf,Zfc}`, `Ty::Set`, `∈ : Set → Set → Prop`,
  `theory pa|zf|zfc` script declarations, Set-domain quantifiers, explicit
  domain checks for quantifier rules, import theory edge table and cache keys,
  and set-script JSON `theory`/`used_axioms`;
- ZFC Z1: fixed-template `ax_ext(a,b) : (∀x (x∈a = x∈b)) → a=b`, `ax_empty() :
  ∃e∀x (x∈e → False)`, `ax_pair(a,b) : ∃p∀x (x∈p = (x=a ∨ x=b))` (ZF/ZFC only,
  no caller-supplied formulas, no `Φ`), and `library/set/` proofs of empty
  existence+uniqueness, pair uniqueness, singleton existence+uniqueness and
  subset antisymmetry;
- ZFC Z2: mode-checked `ax_sep(a,P) : ∃b∀x (x∈b = (x∈a ∧ P(x)))` and
  `ax_repl(a,R) : (∀x (x∈a → ∃!y R(x,y))) → ∃b∀y (y∈b = ∃x (x∈a ∧ R(x,y)))`
  with trusted I/K/B/C/S head reduction, first-order formula whitelist,
  fresh internal Set atoms, raw free-parameter pre-scan, explicit work stack/budgets
  (`ErrorKind::NotFirstOrder`, `ErrorKind::ModeBudgetExceeded`), and a single
  sort transaction; proofs of intersection existence, no universal set and
  replacement singleton images;
- ZFC Z3: fixed-template `ax_union(a) : ∃u∀x (x∈u = ∃y (y∈a ∧ x∈y))`,
  `ax_power(a) : ∃p∀x (x∈p = ∀t (t∈x → t∈a))`, `ax_infinity() : ∃i Ind(i)`
  (Ind contains an empty set and is closed under `Succ(x,s) : ∀t (t∈s = (t∈x ∨ t=x))`),
  and `ax_foundation(a) : (∃x (x∈a)) → ∃x (x∈a ∧ ¬∃y (y∈x ∧ y∈a))`;
  proofs of binary union, power self-membership, foundation `x∉x`, omega
  existence/inductivity/minimality/uniqueness and separation-based induction;
- ZFC Z4: `ax_choice(f)` available only in ZFC, with premise
  `NonEmpty(f) ∧ ∀a∈f ∀b∈f (a=b ∨ ¬∃x (x∈a∧x∈b))` and conclusion
  `∃c ∀a∈f ∃!x (x∈a∧x∈c)`; proof library for Kuratowski ordered pairs and
  injectivity, Cartesian products via power set+separation, relation/function/
  domain/range/surjection definitions, ZF diagonal Cantor theorem (no AC), and
  tagged pairwise-disjoint fibers producing a choice function; ZF scripts cannot
  call/import choice;
- ZFC Z5: independent `library/set/catalog.json` and generated
  `docs/set-library.md` covering 23 set sources/39 public exports, with theory,
  RPN, conservative axioms, exact DAG/digests, clients, and all ten fixed axioms'
  positive/negative evidence; `tools/verify_set_catalog.py` audits coverage and
  leaves the two PA catalogs/scopes unchanged.

It does not claim:

- complete type/sort soundness beyond the fixed signature environment;
- complete first-order logic (quantifiers range over one kernel-fixed domain,
  `Nat` in PA or `Set` in ZF/ZFC);
- a larger arithmetic library than PA-Core 1.0: number theory (divisibility,
  division with remainder, gcd/lcm, primes, finite encodings) is planned
  separately;
- classical double-negation elimination or excluded middle *for constructive
  files*; they are available only through the `classical` opt-in;
- decidability or completeness;
- import/export compatibility with Lean, Coq, Isabelle or Metamath;
- a cross-run theorem cache or a portable proof-object format (imports are
  replayed source, cached only within one process).

These are tracked limitations, not hidden behavior.  The detailed trust
argument is in `docs/trust.md`.

## 12. Non-Goals for This Phase

All three milestones are complete and PA-Core 1.0 is released on top of them.
Non-goals for this phase:

- full ZF/ZFC metatheory beyond the axiom list (Z0–Z5 implement the theory
  switch, `Set` domain, `∈`, script/import policy/JSON fields, all ZF axioms,
  ZFC choice, and the independent set catalog; the development does not claim a
  metatheoretic independence proof for AC, PA interpretation on omega, or the
  later omega arithmetic extensions; the catalog records extension status as
  in-progress);
- number theory and higher-order logic;
- Lean/Metamath import/export;
- RL training, beam search or model serving;
- parallel checking within a proof (independent root batches can run concurrently);
- combinators beyond `I/K/B/C/S/Φ`;
- aggressive proof compression;
- classical reasoning outside the explicit `classical` opt-in.

The three quantified theorems are executable, the deduction layer is
implemented without a mutable context, bracket abstraction and predicate
normalization are available as untrusted elaboration, existential elimination
and primitive order reasoning are checked, the key ill-sorted terms and
malformed deductions are rejected, and the trusted kernel and flat proof format
are intact. General S abstraction and deep structural display are implemented.
PA-Core 1.0 supplies the checked arithmetic library.  ZFC Z0 supplies the
theory-scoped `Set` domain and membership constant; ZFC Z1 supplies
extensionality, empty set and pairing; ZFC Z2 supplies mode-checked separation
and replacement; ZFC Z3 completes the ZF axioms and omega/induction; ZFC Z4
supplies the ZFC-only choice axiom, ordered pairs/cartesian products/functions,
ZF Cantor theorem and tagged-fiber choice functions; ZFC Z5 releases the
independent set catalog and theorem index.  Later work may extend the set
library with omega arithmetic/PA interpretation; PA-NumberTheory 1.0, proof
compression and parallel checking are tracked separately.
