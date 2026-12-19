# Calculus extension design: parameters, generalization, deduction, exists and order

M3 separates pointwise graph laws from existence packages. This allows
reuse with a supplied graph or a local existential witness. See the
[function interface](math.md#m3-functions-and-relations).

[Math M2](math.md) compiles set expressions into membership propositions,
then transports pointwise proofs along membership equations and applies
extensionality. Local object construction is independent of simplification.

M1 uses ZF module parameters for proposition and predicate schemas. For instance,
`Ball(A,P)` expands to `∀x. x∈A → P(x)`; use `normalize` on the alias before
applying an elimination theorem stated with the expanded predicate. Uniqueness
is oriented `P(y) → y=x` for witness `x`, with the membership guard inside
the predicate for bounded uniqueness. See [the combined client](../examples/foundation/ball_member.zp).

For library maintenance, `tools/generate_logic.py` and `tools/generate_bounded.py`
regenerate their proof/client pairs from the repository root, except for the
handwritten bounded `defs` pair. Quantifier modules are handwritten. Publish
`logic_*`, `quant_*` and bounded file-stem steps (`ball_mem` for `defs`);
reference each explicitly in the same relative client path. Only kernel replay,
not generation, validates those proofs.

Math library M0 keeps name resolution and proof abbreviation separate:
[definitions](m0-definitions.md) reuse terms across replay frames, while
[macros](m0-macros.md) use explicit SSA edges for every premise. Catalog search
operates offline on canonical postfix groups, never feeding display into replay.

This document records the design decisions behind the three quantified milestone
proofs.  It states what is implemented now, what is deliberately not, and the
exact side conditions that keep the trusted core sound.

Status (later milestones marked in the table):

| item | status | where |
|------|--------|-------|
| M1 `∀n. natp n → natp n` | checked | `examples/universal_identity.zp` |
| M2 `∀n. natp n → n + 0 = n` | checked | `examples/plus_zero_universal.zp` (+ primitive twin) |
| M3 `∀n. natp n → 0 + n = n` | checked | `examples/zero_plus_universal.zp` |
| falsity / negation | implemented | `False`, `ax_false_elim`, surface `¬` |
| sort gate (`Signature validation`) | implemented, with rollback on failure | `crates/zeta-core/src/sort.rs` |
| value numbering (GVN) + replay worlds | implemented, opt-in | `crates/zeta-core/src/gvn.rs`, `docs/gvn.md` |
| long-lived session (one kernel, imports amortized) | implemented | `zeta_syntax::Session`, `zetaprover batch` |
| independent root batches (separate processes, sequential steps) | implemented, opt-in | `tools/replay_all.py -j N` |
| universal generalization | implemented | `Kernel::forall_intro` |
| existential introduction / elimination | implemented | `Kernel::ax_ex_intro`, `Kernel::ex_elim` |
| assumptions / deduction | implemented with interned hypothesis sets | `Kernel::assume`, `Kernel::deduct`, `Kernel::close` |
| successor recursion for `+` | implemented | `Kernel::ax_plus_succ` |
| Nat closure for `+` | implemented | `Kernel::ax_natp_plus` |
| multiplication `*` | implemented | `Kernel::ax_mul_0`, `Kernel::ax_mul_succ`, `Kernel::ax_natp_mul` |
| classical opt-in | implemented as one axiom + `classical` file declaration (default in ZF/ZFC) | `Kernel::ax_lem`, `is_classical_axiom` in `rules.rs` |
| theory-scoped domains (v0.18.0, ZFC Z0) | implemented (`Theory`, `Ty::Set`, `∈`, `theory pa\|zf\|zfc`) | `crates/zeta-core/src/{kernel,sort}.rs`, `crates/zeta-syntax/src/script_parser.rs` |
| set-theory axioms and first library (v0.19.0, ZFC Z1) | implemented (`ax_ext`, `ax_empty`, `ax_pair`; `library/set/`) | `crates/zeta-core/src/kernel.rs`, `library/set/` |
| separation/replacement mode checker (v0.20.0, ZFC Z2) | implemented (`ax_sep`, `ax_repl`; trusted first-order checker) | `crates/zeta-core/src/mode.rs`, `crates/zeta-core/src/kernel.rs`, `library/set/` |
| Peano successor separation | implemented | `Kernel::ax_succ_ne_zero`, `Kernel::ax_succ_injective` |
| propositional extensionality | implemented | `Kernel::ax_iff_intro`, `iff_intro` macro |
| primitive `≤` / `<` order | implemented | `Kernel::ax_le_*`, `Kernel::ax_lt_*`, `ax_not_lt_zero` |
| `≥` / `>` / `↔` surface sugar | implemented (untrusted, zero kernel cost) | `crates/zeta-syntax/src/term_text.rs` |
| checked lemma imports | implemented (source replay, namespaced exports, parameter scoping, import-time substitution, per-run cache) | `import NAME = "path.zp" [(p := t, ...)]` in `crates/zeta-syntax/src/script.rs` |
| λ surface syntax / bracket abstraction | implemented (untrusted, general S basis) | `crates/zeta-syntax/src/bracket.rs` |
| predicate unfold/fold macros | implemented as proof-producing normalizers | `unfold_pred`, `fold_pred` in `crates/zeta-syntax/src/macros.rs` |
| derived-rule macros | implemented, including `nat_ind`, `exfalso`, `deduct_mp`, `iff_intro`, `weaken` | `crates/zeta-syntax/src/macros.rs` |
| truncated subtraction | implemented | `Kernel::ax_sub_*`, `Kernel::ax_natp_sub` |
| conjunction | implemented constructively | `Kernel::ax_and_intro/left/right` |
| disjunction | implemented | `Kernel::ax_or_intro_left/right`, `Kernel::ax_or_elim` |
| function congruence | implemented | `Kernel::congr_fun` |
| weakening / Hilbert A1 | implemented | `Kernel::ax_imp_1`, `weaken` macro |
| addition monotonicity / cancellation | implemented | `Kernel::ax_le_plus*` |
| PA-Core 1.0 theorem library | released: 123 modules, 145 exports | `library/`, `library/catalog.json` |

The next extension points are listed at the end of this document.

## 1. What the milestones need

The targets are

```text
M1   ∀n. natp n → natp n
M2   ∀n. natp n → n + 0 = n
M3   ∀n. natp n → 0 + n = n
```

Neither proof may introduce a Gentzen context, a goal stack or a tactic state,
and the proof artifact must stay a flat SSA-style dependency DAG.  The kernel
already had:

* axiom schemas (so an axiom can be instantiated at any term),
* modus ponens,
* equational rewriting,
* universal *instantiation* (`ax_forall_inst`).

M1 and M2 needed one new logical rule: a way to *package* a proof about an
admissible arbitrary argument into a universal theorem.  That is
`forall_intro`.

M3 needs two further ingredients:

1. the successor recursion equation of addition,
   `natp x → natp y → x + succ y = succ (x + y)`, so the induction step has a
   rule linking `0 + succ n` to `0 + n`;
2. a way to prove an implication such as `natp n → (p n → p (succ n))` from a
   derivation that uses `natp n` and `p n` as temporary hypotheses.  That is
   the deduction layer of §6.

Both remain compatible with the flat artifact: hypotheses are explicit,
immutable data on each derivation node.

## 2. Parameters: admissible arbitrary arguments without binders

There is no bound-variable syntax and no substitution in the kernel.  Instead:

* The reserved atoms `0`, `succ`, `+`, `=`, `→`, `∀`, `natp`, `I`, `K`, `B`,
  `C`, `S`, `Φ`, `False` are *constants* with fixed signatures.
* Every other atom is a **parameter**.  It is a schematic placeholder for one
  admissible, arbitrary value.  A parameter gets exactly one persistent sort per
  kernel instance (see §5), so `x` cannot silently be a `Nat` in one step and a
  proposition in the next.

Because axiom schemas may be instantiated at any term, instantiating at a
parameter is exactly the usual Hilbert-schema use of a metavariable.  Proving a
statement for such a parameter is proving it for an arbitrary value, subject to
the freshness condition in §3.  No binder, scope or substitution machinery is
introduced.

## 3. Universal generalization: `forall_intro`

```text
forall_intro(p, x, @p_x)     Γ ⊢ p x   ⟹   Γ ⊢ ∀p
```

Implemented in `zeta_core::Kernel::forall_intro`.  The side conditions are
checked on the finished derivation:

1. `x` is an atom;
2. `x` is not one of the reserved constants (so `natp 0` can never be
   generalized over `0` into `∀natp`, which would be false);
3. the premise's proposition is *syntactically* `p x` (curried application of
   `p` to `x`);
4. `x` does not occur in `p` — the **predicate eigenparameter condition**;
5. `x` does not occur in any hypothesis in `Γ` — the **open-derivation
   eigenparameter condition**;
6. the resulting `∀p` passes the sort gate, which forces `p : D → Prop`, and the
   kernel explicitly constrains `x : D` in the same sort transaction, where `D`
   is the theory's individual domain (`Nat` in PA, `Set` in ZF/ZFC); the explicit
   check is needed because a constant predicate such as `K P` ignores `x`.

Why condition 4 is required: if `p` mentions `x`, then `p` is not a fixed
predicate but a family, e.g. `p = λy. y = x`.  Then `p x` is `x = x`, which is
provable, while `∀p` is `∀y. y = x`, which is false for an arbitrary `x`.
Condition 4 excludes exactly this capture of the parameter by the predicate.

Why condition 5 is required: a derivation may be conditional on `natp x` or
any other formula mentioning `x`.  Generalizing over `x` while such a
hypothesis is open would package a fact about one arbitrary placeholder as a
fact about all values.  The check scans every term in `Γ`.

Why condition 2 is required: a reserved constant is not a schema placeholder.
The theorem `natp 0` must not be turned into `∀n. natp n`.

Soundness argument: in the intended simply typed model, if a derivation of
`p(x)` from `Γ` is valid for the schematic parameter `x`, and neither `p` nor
any hypothesis in `Γ` depends on `x`, then the derivation works for every value
of `x`; this is precisely `∀x. p(x)`.

The rule consumes one derivation and returns one with the same hypothesis set.
It reads no global state, so the trace stays a flat DAG.  In particular there
is no rule that looks at a "current context".

## 4. Canonical M1 target (notation note)

An earlier draft of `GOAL.md` and `SPEC.md` wrote the M1 predicate as

```text
(→ natp natp I Φ)
```

Read as the authoritative RPN tree, `(t1 … tn head)` is `head(t1, …, tn)`, so
this is `Φ(→, natp, natp, I)`, i.e. the *instance* `P_id I` of

```text
P_id = Φ(→, natp, natp) = (→ natp natp Φ)
```

`Φ(→, natp, natp, I)` unfolds to `natp I → natp I`.  That is ill-sorted:
`natp : Nat → Prop` but `I` is a function.  It also cannot be the target of `∀`,
whose declared signature is `(Nat → Prop) → Prop`.

The canonical, well-sorted tree for the prose target `∀n. natp n → natp n` is

```text
((→ natp natp Φ) ∀)
```

and that is what `examples/universal_identity.zp` checks.  The trace also
contains the instance at the parameter, `P_id x = (→ natp natp x Φ)`.
`GOAL.md` and `SPEC.md` now both use the corrected predicate.

## 5. Sort checking (`Signature validation` in `GOAL.md`)

The AST remains untagged.  Instead, every proposition stored in a `Thm` is
reconstructed against the intended signature environment before the theorem
value is created (`zeta-core/src/sort.rs`):

```text
False : Prop
0 : Nat                         succ : Nat -> Nat
+ : Nat -> Nat -> Nat           natp : Nat -> Prop
= : A -> A -> Prop              → : Prop -> Prop -> Prop
∀ : (D -> Prop) -> Prop          D = Nat in PA, Set in ZF/ZFC
∈ : Set -> Set -> Prop          enabled in ZF/ZFC, ordinary parameter in PA
I : A -> A                      K : A -> B -> A
B : (B -> C) -> (A -> B) -> A -> C
C : (A -> B -> C) -> B -> A -> C
S : (A -> B -> C) -> (A -> B) -> A -> C
Φ : (A -> B -> Prop) -> (Nat -> A) -> (Nat -> B) -> Nat -> Prop  (PA only)
```

In set theories the arithmetic vocabulary and `Φ` are disabled at the sort gate
rather than becoming parameters; bracket abstraction falls back to I/K/B/C/S so
no `Φ` appears in set-mode terms.

The checker is first-order unification with an occurs check.  Polymorphic
constants are instantiated freshly per occurrence; parameters keep one
persistent sort per kernel.  A **failed** check rolls its bindings back, so a
rejected theorem cannot pin a parameter (or refine an existing variable) and
make a later, unrelated check fail.  Consequently

```text
natp (natp 0)      rejected   (natp expects Nat, got Prop)
succ (natp 0)      rejected   (succ expects Nat, got Prop)
ax_Phi(x,x,x,x)    rejected   (x cannot be four incompatible sorts)
```

are rejected without adding `term` / `unop` / `binop` tags.  This is the
"checker whose result is required before a theorem-producing rule runs" from
the goal, implemented inside the trusted core rather than in the parser.

Limitations: the checker validates the *declared* signatures; it is not a
dependent type theory, has no polymorphism beyond the fixed combinator
schemas, and does not attempt principal types.  It can only reject, never
rewrite.

## 6. Assumptions and deduction (implemented)

M3 needs assumptions.  The induction step is proved at an arbitrary parameter
`x` under two hypotheses, `natp x` and `p x`, and is then discharged into

```text
natp x → (p x → p (succ x)).
```

The implementation keeps the artifact flat by putting `Γ` on every node as
immutable data, exactly as designed in v0.2.0.  There is no mutable context.

### Representation

A derivation is `Γ ⊢ P`, where `Γ` is an immutable, sorted, deduplicated set of
proposition terms carried by the node.  A `Thm` is

```rust
pub struct Thm {
    kernel: u64,
    prop: TermId,
    hyps: u32,       // index into Kernel::hyp_sets; index 0 is ∅
}
```

The kernel owns a table `hyp_sets: Vec<Arc<[TermId]>>` and a hash index from
canonical set to id.  The table and index share the same allocation.  Index
`0` is the empty set.  `Thm` stays `Copy`, and the
hypothesis set cannot be detached from the conclusion.  `Thm::is_closed()`
reports `hyps == 0`.

### Rules

```text
assume(P)                  {P} ⊢ P
axiom instance               ∅ ⊢ A
mp(d1, d2)                 Γ1 ∪ Γ2 ⊢ Q          from Γ1 ⊢ P, Γ2 ⊢ P → Q
congr(d, x)                Γ ⊢ a x = b x        from Γ ⊢ a = b
rewrite(d1, d2)            Γ1 ∪ Γ2 ⊢ φ[b]       from Γ1 ⊢ a = b, Γ2 ⊢ φ[a]
rewrite_at(d1, d2, path)   Γ1 ∪ Γ2 ⊢ φ[b]       at the explicit occurrence
forall_intro(p, x, d)      Γ ⊢ ∀p               from Γ ⊢ p x, x ∉ p, x ∉ Γ
deduct(d, H)               Γ \ {H} ⊢ H → P      from Γ ⊢ P with H ∈ Γ
close(d)                   Thm                  from ∅ ⊢ P
```

`rewrite` under a hypothesis is the same substitution principle; every rule
unions the sets of its premises, so an open derivation stays open until all of
its assumptions are discharged.

### Discharge

`deduct` is the deduction theorem.  Semantically, `Γ ∪ {H} ⊨ P` implies
`Γ ⊨ H → P`.  It requires `H` to be present in the node's hypothesis set and
removes exactly that one occurrence (sets are deduplicated, so one `deduct`
discharges the hypothesis completely).

The implementation keeps `deduct` as a primitive kernel rule rather than
expanding every use into

```text
ax_imp_1(p, q)      p → (q → p)
ax_imp_2(p, q, r)   (p → (q → r)) → ((p → q) → (p → r))
```

plus a syntactic induction over the derivation.  Both presentations are
equivalent for closed theorems; the hypothesis-set presentation is the one that
keeps the proof trace flat and makes the dependency on assumptions explicit.
The two Hilbert schemas are therefore not in the current kernel.

### Eigenvariable / freshness

For `forall_intro` on an open derivation, the parameter `x` must not occur in
the predicate **and** must not occur in any hypothesis in `Γ`.  Both checks are
implemented; the second is exercised by the M3 step before the hypotheses are
discharged.  This is the standard ∀-introduction side condition, and it is the
only place where a freshness obligation appears.

### Why this is not Gentzen

There is no judgement `Γ ⊢ P` with `Γ` supplied implicitly by a mutable
context, no goal stack, no sequent calculus introduction/elimination symmetry.
Each node's hypothesis set is explicit immutable data, and the proof remains a
flat, sequentially checkable DAG.  A script can be checked in any order that
respects dependencies.

### Closing condition

Only a node with `Γ = ∅` may be reported as a theorem.  `Kernel::close` rejects
a non-empty set with `OpenDerivation`; the script executor applies the same gate
to the final step, so `check` can never succeed on an open derivation.  A
temporary assumption is therefore impossible to leak by construction.

## 6.1 M3: the induction proof

The target is

```text
∀n. natp n → 0 + n = n.
```

The induction predicate is `p = λn. 0 + n = n`, encoded as
`(= (0 +) I Φ)`.  `ax_nat_ind(p)` gives

```text
p 0 → (∀x. natp x → (p x → p (succ x))) → (∀x. natp x → p x).
```

* **Base.** `0 + 0 = 0` is derived from `ax_plus_0` at `0` and `natp 0`, then
  folded into `p 0` through the `Φ` and `I` equations.
* **Step.** At an arbitrary `x`, `assume(natp x)` and `assume(p x)` open the
  derivation.  Unfolding `p x` gives `0 + x = x`.  `ax_plus_succ(0, x)` gives
  `natp x → 0 + succ x = succ (0 + x)`; two `mp`s and one `rewrite` yield
  `0 + succ x = succ x`, which folds back into `p (succ x)`.  Two `deduct`s
  discharge `p x` and `natp x`.
* **Generalization.** The point-free `Φ`/`B` equations fold the readable step
  into `step_pred x`; `forall_intro` then packages it as the quantified step.
* **Induction.** Two `mp`s with `ax_nat_ind(p)` close the proof.

The executable form is `examples/zero_plus_universal.zp` (52 expanded steps);
the trusted-kernel reference is `crates/zeta-core/tests/induction.rs`.

## 6.2 Successor recursion for addition

M2 exposed right-zero as an axiom.  M3 adds the missing recursion equation

```text
ax_plus_succ(x, y) : natp x → natp y → x + succ y = succ (x + y).
```

With `ax_plus_0` this is the usual recursive definition of `+` on its second
argument.  The left-zero rules quoted in the milestone description are derived
instances, not extra axioms:

```text
0 + 0 = 0              from ax_plus_0 at 0 and natp 0
0 + succ y = succ (0 + y)
                       from ax_plus_succ(0, y), natp 0 and natp y
```

## 7. Derived-rule macros and feature layers (`Derived-rule layer` in `GOAL.md`)

The macros are untrusted elaboration and live in `zeta-syntax/src/macros.rs`.
Each expands to primitive kernel calls in order:

```text
instantiate_mp(@∀p, p, x)            =  ax_forall_inst(p, x); mp(@∀p, @inst)
unfold_phi(@t, f, g, h, x)           =  ax_Phi(f, g, h, x); rewrite(@eq, @t)
unfold_i(@t, x)                      =  ax_I(x); rewrite(@eq, @t)
exfalso(@false, P)                   =  ax_false_elim(P); mp(@false, @elim)
deduct_mp(@premise, @implication, H) =  mp(@premise, @implication); deduct(@mp, H)
rewrite_then_mp(@eq, @premise, @imp) =  rewrite(@eq, @premise); mp(@rewritten, @imp)
nat_ind(p, @base, @step)             =  ax_nat_ind(p); mp(@base, @ind); mp(@step, @ind2)
unfold_pred(@thm, p, x)              =  normalize p x; rewrite(@eq, @thm)
fold_pred(@thm, p, x)                =  normalize p x; ax_eq_sym; mp; rewrite(@normal_eq, @thm)
```

The script executor records the expanded primitive steps
(`name#1`, `name#2`, …) in the trace, and binds the source-level name to the
last one.  `examples/plus_zero_universal.zp` (macro form) and
`examples/plus_zero_universal_primitive.zp` (primitive form) are the same
proof; a test asserts that their checked traces are identical.  The M3 example
is replayed with `nat_ind` and compared step-for-step with the primitive
induction, including the expanded rule names and propositions.  The lambda +
macro M3 example uses `unfold_pred` / `fold_pred`; §7.1 describes the
proof-producing normalizer.

## 7.1 Bracket abstraction and predicate normalizers

### Lambda surface syntax

The kernel has no binder syntax.  `term_text.rs` accepts `λx. body` (and the
ASCII `\x. body`) and elaborates it with standard bracket abstraction in
`bracket.rs`:

```text
[x] x          = I
[x] M          = K M                       if x ∉ M
[x] (M N)      = C ([x] M) N               if x ∈ M, x ∉ N
[x] (M N)      = B M ([x] N)               if x ∉ M, x ∈ N
[x] (M N)      = S ([x] M) ([x] N)       if x ∈ M, x ∈ N
```

For a Nat-to-Prop body whose head and earlier arguments do not mention `x`,
the optimized rule

```text
[x] (h a1 … an) = Φ (h a1 … a_{n-2}) ([x] a_{n-1}) ([x] a_n)
```

produces the canonical forms used by the milestone proofs, e.g.

```text
λn. ((0 n +) n =)   ⟹   Φ(=, (+ 0), I)   = (= (0 +) I Φ)
λn. ((n succ) $p)   ⟹   B p succ
λn. ((n $p) ((n succ) $p) →)  ⟹  Φ(→, p, B p succ)
```

The elaborator also η-reduces `B M I` to `M`, but only when
`Kernel::term_is_function(M)` confirms that `M` has an arrow sort.  This guard
is essential: without it, `λx. 0 x` would compile to the constant `0`, silently
changing the proposition instead of letting the sort gate reject it.

Bound variables are renamed with `Kernel::fresh_atom`, which creates an
**unregistered** atom.  A later `atom(name)` with the same string creates a
different `AtomId`, so a free atom such as `x#0` cannot be captured by the
binder placeholder even through the public `parse_term` / `intern` API.  The
abstraction result is checked to be free of the bound atom.

The lambda result is an untrusted term; the kernel's sort gate validates it
when it is used in a theorem.

### General S abstraction and specialized fork

`S : (A → B → C) → (A → B) → A → C` handles the branch in which the variable
occurs on both sides of an application. It returns Nat, Prop or a function,
so `λn. n + n` elaborates to `S + I` and nested/function-valued lambdas work.
The trusted schema `ax_S(f,g,x)` proves `S f g x = f x (g x)` through the same
transactional sort gate as every other axiom.

Φ keeps its specialized Nat-to-Prop signature. The compact fork optimization
runs only when `term_is_nat_predicate_body(body, param)` infers a Prop body
and a Nat parameter, without forcing an unknown sort. This read-only query
restores the substitution and parameter table on success and failure. Existing
M3 predicates keep their canonical form and 47-step expanded proof.

Application heads are recovered with `Kernel::atom_term(head)`, which preserves
exact atom identity. Re-interning a fresh binder's display name would create a
new free atom and break nested lambdas and bound function heads. Tests cover
`λf. λx. f x`, nested predicates, and duplication at Prop/function sorts.

### Proof-producing normalizer

`unfold_pred(@thm, p, x)` and `fold_pred(@thm, p, x)` are untrusted macros in
`macros.rs`.  They compute the normal form of `p x` under the combinator
equations

```text
I x = x,  K x y = x,  B f g x = f (g x),
C f x y = f y x,  S f g x = f x (g x),
Φ f g h x = f (g x) (h x)
```

and produce a proof of `p x = normal` using only primitive calls:

1. if `p x` is itself a reducible prefix, start with its `ax_*` equation;
   otherwise start with `ax_eq_refl(p x)`;
2. find the first reducible prefix in the right-hand side (root-first);
3. build its one-step equation: `ax_*` for the combinator prefix, then
   `congr` once per extra spine argument
   (`I f = f`, `I f x = f x`, …);
4. `rewrite_at` that equation at path `[1] ++ redex_path`;
5. repeat until no redex remains.

`unfold_pred` then rewrites `@thm` with `p x = normal`; `fold_pred` applies
`ax_eq_sym` + `mp` to get `normal = p x` and rewrites with that.  A flat
application spine has no subterm for a prefix like `B f g x` inside `B f g x y`;
`congr` is what makes the prefix reducible without pretending the remaining
arguments do not exist.  A reducible term is never returned as a normal form.

The lambda + macro M3 example (`examples/zero_plus_universal_short.zp`) uses
18 source steps and expands to 47 primitive steps.  The base case's `P0 0`
chain is normalized with `unfold_pred`, the induction step is stated in
unfolded-equation form, and `fold_pred` maps it back to `step_pred x`.

## 7.2 Falsity and defined negation (v0.5.0)

The trusted extension is one reserved constant `False : Prop` and the schema
`ax_false_elim(P) : False → P`, checked with the existing transactional sort
gate. Negation is defined in the untrusted surface layer: `(P ¬)` is exactly
`(P False →)`, while bare `¬` is `(→ False C)` and may be composed with
predicates. Saturated aliases of that same combinator also elaborate to the
implication definition. Ordinary parameter and lambda binding rules still apply.

`mp(@p, @not_p)` gives a contradiction carrying both hypotheses. Applying
`ax_false_elim(Q)` by `mp` yields Q with the same hypotheses. `deduct(@false, H)`
proves `¬H` after removing H, leaving all other hypotheses intact. This requires
no new inference rule, theorem representation, tactic state or mutable context.
No classical double-negation elimination is assumed.

The executable examples prove `¬False` in two primitive steps and `P → ¬¬P`
in five. Kernel tests cover hypothesis preservation, open-proof rejection,
reserved-constant generalization, invalid sorts and rollback after a rejected
ex-falso instance. Script tests compare negation with its explicit implication
trace and exercise lambda predicates, first-class negation and aliases through
`fold_pred` / `unfold_pred`.

## 7.3 Nat closure for addition

`ax_natp_plus(x,y)` provides `natp x → natp y → natp (x + y)`. It is a
transactionally sort-checked arithmetic schema, analogous to `ax_natp_succ`,
and enables compound expressions such as `a + b` to be used as instances in
future associativity and commutativity derivations. The first closed client is
`compound_plus_zero.zp`, which demonstrates the full assumption/instantiation/
normalization/deduction pipeline on a compound sum. `compound_left_zero_congr.zp` adds the nested
plus rewrite component, with orientation checked by the kernel. `plus_assoc_zero.zp` then composes the
left and right zero equations using `ax_eq_trans`. `plus_assoc_succ.zp` shows
the successor case: recursive equations are rewritten through the induction
hypothesis and composed with transitivity.

## 7.4 Peano successor separation

`ax_succ_ne_zero()` and `ax_succ_injective(x,y)` are trusted, sort-checked
axiom schemas. Nonzero is represented as `¬(succ 0 = 0)`, not `succ 0 → False`,
because only propositions may be implication antecedents. Injectivity requires
its arguments to infer as Nat; unknown parameters are allowed to unify to Nat,
while explicitly proposition-sorted arguments are rejected transactionally.

The examples `library_param.zp` and `succ_cancel_imported.zp` show the
source-level library pattern: export a closed schema with free parameters,
instantiate it at import time with `(x := 0, y := (0 succ))`, then compose it
with `mp` and `deduct`. Quantified theorems can also be reused through
`instantiate_mp` and `unfold_pred`; §7.5 documents the export, scoping and cache
rules.

### False elimination macro

`exfalso(@false,P)` emits `ax_false_elim(P)` followed by `mp(@false,@elim)`.
It is the readable form for contradiction elimination and remains fully visible
in the primitive trace.

### Deduction composition macro

`deduct_mp(@premise, @implication, H)` is an untrusted derived macro that emits
`mp(@premise,@implication)` then `deduct(@mp,H)`. It is useful immediately after
importing a concrete lemma, but does not add kernel power or hide hypotheses.
Its primitive trace is tested against the hand-written two-step script.

### Universal addition associativity

`plus_assoc_induct_c.zp` uses `P = λc. (a+b)+c = a+(b+c)`.
The imported base equation is folded into `P 0`. The successor component is
applied under explicit Nat and equality hypotheses; `deduct2` discharges the
IH before `natp(c)` to obtain the exact induction-step implication order.
`fold_pred` and `forall_intro` provide the step theorem while preserving
`natp(a)` and `natp(b)`. `nat_ind` unions those hypotheses; both are subsequently
discharged. This yields the 111-step closed induction-over-c theorem.

`plus_assoc_universal.zp` then generalizes b under the sole hypothesis `natp(a)`,
discharges that hypothesis, and generalizes a. Nested λ syntax compiles through
bracket abstraction; all folds emit primitive equality proofs. The final 161-step
theorem quantifies all three parameters. `plus_assoc_instantiated.zp` replays it
and specializes a at `0+0`, proving that theorem reuse does not depend on the
original free parameter names. No new trusted rule is needed.

`deduct2(@thm,H1,H2)` emits two primitive deductions in that order; the resulting
implication is `H2 → H1 → conclusion`. Each hypothesis must actually occur in
the corresponding kernel theorem's hypothesis set.

## 7.5 Checked lemma imports

The script layer accepts

```text
import NAME = "path.zp"
import NAME = "path.zp" (param := term, ...)
```

This is not a serialized `Thm` interchange format: the untrusted executor reads
and parses the file, then replays every declaration and primitive rule against
the caller's existing `Kernel`. The imported script's final derivation must be
closed, and no `Thm` field ever crosses a file boundary.

**One file is a library module.**  A single import exports all of its named
content, so lemmas no longer need one file each:

| reference | meaning |
|-----------|---------|
| `@NAME` | the file's final (closed) theorem |
| `@NAME::step` | every named step, including open `assume` derivations |
| `@NAME::nested` | a nested import's conclusion, recursively qualified |
| `$NAME::term` | every `term` definition of the file |
| `$NAME::param` | the private parameter atom described below |

`$NAME::term` references the already elaborated term value; it is not macro
substitution. In particular, free parameters in that value are not rebound by a
later surface `λ`. If a helper depends on a lambda-bound parameter, apply it
inside the lambda body or abstract that parameter in the helper definition.
This keeps term references hygienic and makes their RPN identity explicit.

Open imported steps keep their hypothesis set, so the caller can discharge them
with `deduct`; the closure gate applies only to the file's last derivation.

**Parameters are private to the import.**  A free atom of an imported file is
not the caller's atom of the same spelling: each import gets a private atom
namespace, displayed as `param@NAME`, and the caller spells it as
`$NAME::param`.  This is what makes composition order-independent.  Before
v0.13.0 the kernel's persistent parameter sort made loading a lemma depend on
which names the caller had already used: importing a file that used `a` at `Nat`
pinned the caller's `a`, so a later `a` at `Prop` was rejected (and conversely).
Two sibling libraries may now reuse a spelling at different sorts.

**Substitutions instantiate the schema.**

```text
import inj = "library_param.zp" (x := 0, y := (0 succ))
```

elaborates `0` and `0 succ` in the importing scope and replays the file with
`x`, `y` bound to them, so every exported theorem of that import mentions the
caller's terms.  A binding that matches no free parameter is rejected ("not a
free parameter"), and reserved constants cannot be bound.  Substitution adds no
kernel power: the whole file is still replayed rule by rule, so every instance
is re-checked from the axioms.  This replaces hand-written specialization
files; `examples/succ_cancel_imported.zp` now instantiates
`examples/library_param.zp` instead of importing a concrete duplicate.

**One replay per run.**  Imports are cached by canonical path, source digest and
the substitution vector (the source text is compared too, so a digest collision
can only cost a replay).  A second import of the same instance in one run reuses
the `Thm` values that this very kernel already produced; its trace entries carry
an `import/cached/` rule prefix, so `--verbose` / `--json` still contain the
full derivation.  Nothing is deserialized and no rule is skipped, so the cache
cannot make a theorem appear.  The cache is per process by design: a cross-run
cache would have to trust serialized proof state, which would be a proof
certificate format rather than an import optimization.

Resolution is relative to the containing file's directory, so nested theorem
files are relocatable as a tree. A 32-level recursion cap prevents cycles or
malicious nesting from exhausting the host stack.  `import` declarations are
executed before the steps of their file regardless of line order, and `term`
definitions are elaborated before the imports, so a `term` definition cannot
refer to `$NAME::term`.  The kernel's `Thm` remains opaque and kernel-tagged.

## 7.6 Deep structural display

Before building a recursive display view, an explicit stack checks depth and
node count. Inputs exceeding depth 128 or 20,000 visited nodes use an iterative
structural renderer, including when wrapped in a quantifier. The fallback keeps
ordinary infix/negation notation but prints quantifiers as applications instead
of interpreting their predicates. It does not build recursively owned Views,
so construction, rendering and dropping the deep tree avoid stack recursion.
The 2,000-level regression checks the complete output at default stack size.
This is not a general resource-bound claim for all normalization or kernel APIs.

## 7.7 Classical opt-in

Classical reasoning is deliberately *not* part of the constructive default.  The
kernel gains exactly one classical axiom:

```text
ax_lem(p) : p ∨ ¬p          p : Prop
```

It is sort-checked like every other schema, and it is consistent with the
two-valued reading of `Prop` that `ax_iff_intro` already assumes.  DNE
(`¬¬p → p`) is not a second axiom: it is derived from `ax_lem` inside
`examples/classical_dne.zp` with `ax_or_elim` and `ex_falso`.

The *policy* lives in the untrusted executor, not in the kernel:

* A script may start with a single `classical` declaration (case-insensitive,
  before every other statement).  Without it, calling `ax_lem` is an execution
  error that names the missing declaration.
* Classicality propagates transitively: importing a file whose derivation used
  a classical axiom is an error unless the importer declares `classical` too.
  The gate is on **use**, not on the declaration, so a file that declares
  `classical` but proves its theorem constructively stays importable from
  constructive files.
* The flag travels with the per-run import cache entry, so a cached classical
  theorem cannot be smuggled into a constructive file.

Why an executor policy instead of a kernel flag: the kernel stays a logic
kernel, and an alternative driver can still use `ax_lem` knowingly.  The cost is
that "this file is constructive" is a claim about the checker's policy, not a
theorem of `zeta-core`.  The benefit is that classical steps remain visible as
`ax_lem` in every trace, so `grep ax_lem` audits classicality per theorem - the
analogue of Lean's `#print axioms`.

## 8. Existential quantifier, equivalence introduction and order

### 8.1 Why `ex_elim` is primitive

`∃` has the same `(Nat → Prop) → Prop` signature as `∀`.  Introduction is a
plain axiom schema:

```text
ax_ex_intro(p, x)   p x → ∃p
```

Elimination is the dual of `forall_intro`:

```text
ex_elim(p, x, q, @∃p, @(p x → q))   q
  provided x is a non-reserved atom,
           x ∉ p, x ∉ q, x ∉ Γ₁ ∪ Γ₂
```

The rule is primitive rather than an axiom plus a macro.  The natural axiom
form is `(∃p) → (∀ λx. p x → q) → q`, but the kernel has no binder and no
normalizer: the combinator-encoded predicate `Φ(→, p, K q)` is not
syntactically `p x → q` after application.  A macro would have to normalize the
open derivation and then generalize it, which is possible but adds many steps
and moves the key side condition into untrusted code.  Making `ex_elim`
primitive keeps the freshness check in the trusted kernel and gives it exactly
the same `x ∉ p`, `x ∉ Γ` discipline as `forall_intro`.  Both rules call the
shared `ensure_absent_from_term` / `ensure_absent_from_hyps` helpers.
`ax_ex_intro` supplies the witness, and `ex_elim` consumes an *open*
derivation of `p x → q`; the flat hypothesis sets make the eigenparameter
condition checkable on the finished node.

`examples/exists_zero.zp` exercises the explicit primitive introduction path.
At source level, `exists_intro(p,x,@p_x)` expands to `fold_pred`, `ax_ex_intro`,
and `mp`; a Nat witness predicate must include the `natp` conjunct.
`assume_exists(@exists_p,x)` reads the exact predicate from the referenced
existential theorem and emits `assume(p x)`. `unfold_exists(@p_x,@exists_p,x)`
unfolds that same instance. `deduct_hyp(@proof,@hyp_step)` discharges the exact
proposition recorded by an `assume` step. `ex_elim_infer(x,q,@exists_p,@body)`
reads the same predicate and calls primitive `ex_elim`. These helpers avoid
repeating a combinator term by hand; they do not identify different RPN
predicates. The kernel still checks exact premises and enforces `x ∉ p`,
`x ∉ q`, and `x ∉ Γ`. `examples/exists_elim.zp` remains the explicit primitive
pattern for auditing the freshness boundary.


### 8.2 Equivalence introduction

The existing `ax_iff_left` / `ax_iff_right` are the two elimination directions
for `=` on propositions.  The missing introduction direction is propositional
extensionality:

```text
ax_iff_intro(p, q)   (p → q) → (q → p) → (p = q)
```

This is an axiom because it is not derivable from the elimination directions.
In the intended truth-value model of `Prop` it is valid.  The untrusted
`iff_intro(@p_imp_q, @q_imp_p)` macro recovers `p` and `q` from the forward
premise and emits `ax_iff_intro` plus two `mp` steps.  `examples/iff_intro.zp`
proves `natp(0) = natp(I 0)` by rewriting both directions into implications.

### 8.3 Primitive order and zero-cost sugar

`≤` and `<` are `Nat → Nat → Prop` constants.  The axiom set is the standard
Peano order basis:

```text
x ≤ x                                   ax_le_refl
0 ≤ x                                   ax_le_zero
x ≤ succ x                              ax_le_succ
x ≤ y → y ≤ z → x ≤ z                   ax_le_trans
x ≤ y → y ≤ x → x = y                   ax_le_antisym
x ≤ y → succ x ≤ succ y                 ax_le_succ_congr
succ x ≤ succ y → x ≤ y                 ax_le_succ_reflect
x < y → succ x ≤ y                      ax_lt_le_succ
succ x ≤ y → x < y                      ax_le_succ_lt
x < 0 → False                           ax_not_lt_zero
```

The last two axioms define `<` relative to `≤`.  From them and
`ax_le_refl(succ x)`, `x < succ x` is a two-step derivation; see
`examples/order_basics.zp`.  The set is sound in the standard natural numbers
but intentionally incomplete: no trichotomy, addition monotonicity or
`∃`-based characterization is included.

`≥` and `>` are **not** kernel constants.  `term_text::intern` sees an applied
list `(a b ≥)` and builds the primitive `≤ b a` directly; `(a b >)` becomes
`< b a`.  This is zero cost because it happens before the kernel and produces
exactly the primitive term id.  A named alias such as `term ge = ≥` elaborates
to the flipped-relation function `C ≤`, so applying it is a reducible
combinator term; the direct application form is the one that stays
syntactically primitive.  `↔` elaborates to `=`.  Display renders `≤`, `<`,
`∀` and `∃`; it has no `≥`/`>` cases because those symbols never reach the
kernel.

## 9. Truncated subtraction, disjunction and weakening

### 9.1 Subtraction

`- : Nat → Nat → Nat` is primitive with three recursion equations:

```text
a - 0 = a
0 - b = 0
succ a - succ b = a - b
```

No `pred` constant is needed: the third equation recurses on both arguments.
The Nat closure/predecessor/summand axioms (`ax_natp_sub`, `ax_natp_succ_inv`,
`ax_natp_plus_inv`) keep witnesses inside the Nat fragment.

Checked library lemmas:

* `succ a + b = succ (a + b)` by induction on `b` (`left_succ_plus.zp`);
* `a ≤ a + k` by induction on `k` (`le_self_plus.zp`);
* `b ≤ a → b + (a - b) = a` by induction on `a` and a case split on `b`
  (`sub_add.zp`).  The successor branch uses `succ a - succ k = a - k`, the
  induction hypothesis at `k`, and `succ k + x = succ (k + x)`;
* `a - a = 0` (`sub_self.zp`);
* `a ≤ b = ∃k. a + k = b` (`le_exists_add.zp`): the forward direction uses
  `sub_add` at `(b, a)` with witness `b - a`; the backward direction uses
  `a ≤ a + k` and `ex_elim`.

### 9.2 Disjunction and case splits

`∨` has the standard intro/elim schemas.  `nat_cases.zp` proves
`b = 0 ∨ ∃k. b = succ k`; the step picks the right disjunct with witness `b`,
and the vacuous induction hypothesis is added with `weaken`.

### 9.3 Weakening and function congruence

The primitive `deduct` rule only discharges hypotheses already in `Γ`, so a
branch whose conclusion does not use a hypothesis cannot produce the vacuous
implication.  `ax_imp_1(p, q) : p → (q → p)` supplies it; `weaken(@thm, P)`
expands to `ax_imp_1(Q, P); mp`.

`congr_fun(@a_eq_b, f) : f a = f b` is the standard congruence under a fixed
function.  The existing `congr` applies the equation as a function, so the two
rules cover both directions of Leibniz replacement.

### 9.4 Remaining proofs

The following targets have a clear plan but are not yet checked:

* `a - b = 0 ↔ a ≤ b`: the `(←)` direction follows from
  `a ≤ b → ∃k. a + k = b` plus `a - (a+k) = 0` (itself an induction on `a`
  using `succ a + k = succ (a+k)`); the `(→)` direction needs totality or
  trichotomy, or a direct induction on `b` with a case split on `a`.
* `(a - b) - c = a - (b + c)`: induction on `a`, case split on `b`; the
  successor branch reduces both sides to `(a - k) - c` and `a - (k + c)` and
  uses the induction hypothesis.
* trichotomy `a < b ∨ a = b ∨ b < a`: prove totality first
  (`a ≤ b ∨ b ≤ a` by induction on `a` and a case split on `b`), then split
  `a ≤ b` into `a = b` or `a < b` with the successor bridge.

## 10. Explicit next extension points

These are separate tasks, not hidden shortcuts in the milestone proofs:

1. **General function display** and reusable abstraction tooling.
2. **Indexed theorem library**: multi-theorem files, namespaced exports
   (`@lib::step`, `$lib::term`), parameter scoping and import-time
   substitution exist (§7.5), so a library is a tree of `.zp` files.  There is
   no separate index file, no dependency-graph query and no cross-run cache.
3. **Further quantified Peano lemmas** on top of the multiplication axioms:
   `x * succ y = x + x * y` is available, but commutativity, distributivity,
   `(a-b)-c = a-(b+c)`, `a-b=0 ↔ a≤b`, trichotomy and a larger induction library
   are still open.  `mul_one.zp`, `mul_two.zp` and `zero_mul.zp` are the checked
   starting points.
4. **Proof compression / GVN** over the flat DAG, without enlarging the trusted
   core.  v0.17.0 lands the value-numbering half: `--gvn` reuses checked
   derivations within a script and `zetaprover batch` shares parsed imports across
   scripts in one process (`docs/gvn.md`).  The compression half — factoring a
   repeated sub-derivation into a lemma and importing it — is still open;
   `--gvn --gvn-report` lists the candidates.
5. **Parallel checking** of the explicit dependency DAG.

## 11. Point-free helpers (`inst`, `generalize`, `generalize_as`, `normalize`)

`forall_intro` requires its premise to be *syntactically* `p x`, and
`instantiate_mp` requires the predicate term.  Both requirements are what keep
the kernel small, but they forced callers to spell out point-free predicates by
hand.  v0.12.0 moves that work into the untrusted elaborator:

* `inst(@∀p, x)` recovers `p` from the theorem's `∀ p` conclusion, runs
  `ax_forall_inst` + `mp`, then normalizes the instance.  The predicate is
  never written by the caller.
* `normalize(@thm)` contracts every combinator redex in the proposition, one
  `rewrite_at` per redex.  It replaces the pairwise `unfold_pred` calls that a
  multi-predicate body needed.
* `generalize(x, @thm)` infers `p = [x]thm` with bracket abstraction, proves
  `p x = thm`, folds the theorem to `p x`, and applies `forall_intro`.
* `generalize_as(p, x, @p_x)` uses an explicit family when inference over a large
  theorem is costly or the intended predicate should remain visible. It expands
  to `fold_pred(@p_x, p, x)` and `forall_intro(p, x, @folded)`; the kernel still
  checks the exact `p x` premise, parameter sort, and freshness.

The subtlety is the equation `p x = thm`.  Taking the *full* normal form of
`p x` is wrong when `p` is applied to a non-variable argument such as
`p (succ x)`: normalization substitutes the argument into the body, and
abstraction cannot invert that substitution, so the inferred predicate would be
the "substituted" family rather than `p`.  `generalize` therefore searches for
a shortest sequence of single redex contractions from `p x` to the theorem
itself (breadth-first, with node and depth caps) and rewrites the equation's
right-hand side along that chain.  Keeping the predicate applications folded —
`natp x → (p x → p (succ x))` rather than its expansion — is what makes the
inferred predicate exactly the kernel's induction-step formula
`Φ(→, natp, Φ(→, p, B p succ))`.  The unit test
`generalize_infers_the_induction_step_predicate` pins that shape down.

`check` compares the asserted target with the final theorem syntactically first. If
RPN differs, the untrusted executor recursively compares structurally matching
applications, opens corresponding `∀`/`∃` predicates at the same fresh parameter,
and uses a local combinator normal-form comparison where a subtree shape differs.
Both terms must have the same free-parameter identity set, so an already
elaborated `$term` cannot be captured by a later check lambda. The kernel still
holds only the theorem it checked; a disagreeing target is rejected.
## 12. Theory-scoped individual domains (ZFC Z0, v0.18.0)

A kernel instance serves exactly one theory, fixed at construction:
`Theory::Pa` (default), `Theory::Zf`, or `Theory::Zfc` via
`Kernel::with_theory`; `Kernel::theory` reports it.  Sessions mirror this with
`Session::with_theory`, while `Session::new`, `Default` and the old GVN entry
stay PA.  A frame isolates parameters only; it never switches the theory.

The theory determines the individual domain of `∀`/`∃`: `Nat` in PA and `Set`
in ZF/ZFC.  `Ty::Set` is added to the sort checker and `∈ : Set → Set → Prop`
is a built-in constant in set theories.  PA keeps its vocabulary, RPN, η
optimization and `∈`-as-ordinary-parameter behaviour unchanged.  In ZF/ZFC the
arithmetic constants (`0`, `succ`, `+`, `*`, `natp`, `≤`, `<`, `-`) and `Φ` are
reserved but disabled by the sort gate; they are rejected, never silently
converted into free parameters.

All four quantifier paths (`forall_intro`, `ex_elim`, `ax_forall_inst`,
`ax_ex_intro`) explicitly pin their generalized parameter or witness to the
current domain inside the same sort transaction as the final proposition check.
This closes the constant-predicate `K P` route where the body ignores the
variable and the conclusion's sort alone would leave the parameter unconstrained.
The transaction rolls back on failure and commits on success; GVN hits still
validate the domain check before returning a cached theorem.

Scripts read an optional top-of-file `theory pa|zf|zfc` declaration (default
PA); old PA scripts may still use `theory` as an ordinary identifier outside a
declaration.  The parser rejects duplicate, unknown and late declarations.
`execute`, `execute_with_base` and `Session::check` reject a script/kernel theory
mismatch before mutation.  Each import edge is validated from the *current
source file's* declared theory before the cache is consulted:

| caller / imported | PA | ZF | ZFC |
|---|---|---|---|
| PA | allow | reject | reject |
| ZF | reject | allow | reject |
| ZFC | reject | allow | allow |

The frame-local replay key includes canonical parent, file name, source digest/text,
bindings, declared theory, caller theory and effective classical permission so
permission or source changes cannot reuse inapplicable results.  Set-theory
scripts allow `ax_lem` by default (explicit `classical` is redundantly
accepted); PA preserves its classical gate and import propagation.  Set-script
JSON adds `theory` and a stable, deduplicated `used_axioms` conservative
dependency list covering direct calls, macro primitive traces, beta-import
traces and transitive/cached imports; GVN hits do not lose entries.  `rules`
accepts `--theory pa|zf|zfc` (default PA) and reports the implemented stage explicitly.

Z0 adds no set-specific axioms.  The checked set-domain examples
(`examples/set/forall_exists_refl.zp`, `forall_exists_imp_mem.zp`,
`ex_elim_mem.zp`) exercise reflexivity/witness/generalization, deduction with a
chosen witness, and explicit existential elimination followed by
re-introduction.  ZF/ZFC remain incomplete; extensionality, empty set and pairing
(Z1) and the later modes are separate trusted-milestone work.
## 13. ZFC Z1: fixed set axioms and the first set library (v0.19.0)

Z1 adds exactly three trusted set axioms, each constructed by the kernel from
a fixed I/K/B/C/S combinator template (no Φ in set mode, no caller-supplied
formula, no new public constants or `Consts` fields):

```text
ax_ext(a, b)   ⊢ (∀x (x ∈ a = x ∈ b)) → a = b
ax_empty()     ⊢ ∃e (∀x (x ∈ e → False))
ax_pair(a, b)  ⊢ ∃p (∀x (x ∈ p = (x = a ∨ x = b)))
```

`=` between propositions is the existing propositional equality, so the
surface `↔` in the handoff formulas is the kernel's `=` on `Prop`.  The
specialized construction follows the untrusted bracket abstraction of the
natural λ abbreviations in set mode, so scripts can define the same
abbreviations (`Empty`, `Ext`, `Pair`, ...) and their terms hash-cons to the
kernel's template terms.  Because `∈` is an ordinary PA parameter, the three
constructors have an explicit PA guard (`require_set_theory`) before sort
inference; in ZF/ZFC the sort gate checks `Set` arguments and rolls back all
sort bindings on failure.  Kernel tests unfold each template at fresh atoms
through the combinator axioms, checking membership orientation, parameter
order and quantifier scope.

`library/set/` contains the first checked consequences and notes for Z2:

```text
logic/or_idem.zp      (P ∨ P) = P                              12 steps
empty_unique.zp       Empty uniqueness via ext                118 steps
empty_exists_unique.zp  existence + uniqueness, imports 1    223 total (105 local + 118 imported)
pair_unique.zp        pair uniqueness                         244 steps
singleton_exists.zp   singleton from ax_pair(a,a), imports 1 112 total (100 local + 12 imported)
singleton_unique.zp   singleton uniqueness                    153 steps
subset_antisym.zp     subset antisymmetry                     142 steps
```

`examples/set/` clients import these closed theorems and instantiate them (or,
for `empty_chain_client.zp`, eliminate the imported existence-uniqueness
statement to re-derive `∃e Empty(e)`) instead of copying proof bodies.

The hardest authoring steps in Z1 were: (1) recognizing that a kernel fixed
template is a closed lambda applied to arguments, while a script's `λx. ...`
predicate is the specialized beta-normal form; bridging the two takes a
`normalize_term_eq` equation (20 primitive steps for the `Ext` template),
symmetry, MP and rewrite; (2) writing exact normalized proposition terms for
conjunction/predicate arguments (`EmptyE_nf`, `PredB`, `ForallB` in
`empty_exists_unique.zp`) so `ax_and_intro`, `generalize_as` and `exists_intro`
match syntactically; and (3) choosing explicit compact predicates when
generalizing over set variables.  These observations are inputs for a possible
untrusted author helper in Z2; no new macro or kernel rule was added in Z1.
## 14. ZFC Z2: mode-checked separation and replacement (v0.20.0)

`ax_sep(a,p)` proves `∃b ∀x (x∈b ↔ (x∈a ∧ p(x)))` and `ax_repl(a,r)`
proves `(∀x (x∈a → ∃!y r(x,y))) → ∃b ∀y (y∈b ↔ ∃x (x∈a ∧ r(x,y)))`.
The conclusion RPN is built from the fixed I/K/B/C/S templates applied to the
*original* `a` and `p`/`r`; the checker only validates that `p`/`r` are
first-order definable and never rewrites the conclusion.

The trusted checker in `crates/zeta-core/src/mode.rs` is iterative (explicit
`Vec` work stack) and budgeted (`MODE_NODE_BUDGET = 10_000`,
`MODE_REDUCTION_BUDGET = 10_000`).  Before checking it performs a raw-atom
pre-scan over the original terms: every non-built-in atom everywhere (including
inside `K`-erased arguments) must resolve exactly to `Set`.  It then applies the
predicate to a fresh internal Set atom (one for separation, two for replacement)
and checks the resulting formula.  Root head reduction unfolds only saturated
`I/K/B/C/S` redexes with extra arguments preserved; the whitelist admits `False`,
membership, set equality, proposition equality when both sides are formulas,
`→`/`∧`/`∨`, and `∀`/`∃` (whose predicates are applied to fresh Set atoms).  Set
terms must reduce to a verified external set parameter or a current internal
variable; all other heads, residual functions, opaque predicates/free
propositions, mixed/undecided equalities and wrong arities are rejected with
`ErrorKind::NotFirstOrder`.  Budget exhaustion returns
`ErrorKind::ModeBudgetExceeded`.  Validation, mode check, and the final sort
gate share one sort transaction; any failure rolls back all sort pins and
produces no theorem.  Internal fresh atoms are minted directly from the arena
so identity differs from every external atom regardless of display name.

The first Z2 proof library modules:

```text
intersection.zp         separation -> binary intersection          67 steps
russell.zp              separation on x∉x -> no universal set     107 steps
pair_exists_unique.zp   ∀x ∃!y Pair(x,x,y) from ax_pair + pair_unique  722 total
                        (includes the 244-step pair_unique import)
replacement_singleton.zp  ax_repl with Pair(x,x,y) -> singleton image  1290 total
                        (includes the pair_exists_unique import chain)
```

The hardest Z2 proof step was bridging the *generalized* premise formula
`∀x (x∈a → ∃!y Pair(x,x,y))` to the fixed template's beta-normal predicate
form.  Script `generalize` eta-reduces some predicates, while the template's
abstraction over the relation variable leaves eta-expanded variants at two
quantifier sites.  The kernel intentionally has no eta rule.  The proof in
`replacement_singleton.zp` therefore uses the exact normalized template
predicate terms (`PredE`, `PF`, `PE`, `PairY`, `QE`, `AllE`, `AllF`) together
with proof-producing quantifier intro/elimination and `fold_pred` to convert
between the representations; this is all untrusted proof construction.  A
future author helper could automate this eta/fold bridge, but none was added in
Z2 (and no kernel eta rule was introduced).  The other notable implementation
points were: keeping the checker's work stack non-recursive, making the budget
account for both raw-scan nodes and formula nodes, and ensuring the raw-atom
pre-scan runs before `K` can erase a disallowed free parameter.

## 15. ZFC Z3: remaining ZF axioms and omega (v0.21.0)

Four fixed-template axioms complete the ZF axiom list (all ZF/ZFC only; PA
rejected before sort inference; no mode checker needed because no caller-supplied
predicate/relation is involved):

```text
ax_union(a)       ⊢ ∃u ∀x (x∈u ↔ ∃y (y∈a ∧ x∈y))
ax_power(a)       ⊢ ∃p ∀x (x∈p ↔ ∀t (t∈x → t∈a))
ax_infinity()     ⊢ ∃i Ind(i)
ax_foundation(a)  ⊢ (∃x (x∈a)) → ∃x (x∈a ∧ ¬∃y (y∈x ∧ y∈a))
```

`Ind(i)` is `(∃e (Empty(e) ∧ e∈i)) ∧ ∀x (x∈i → ∃s (s∈i ∧ Succ(x,s)))`
with the Z1 `Empty` predicate and `Succ(x,s) := ∀t (t∈s ↔ (t∈x ∨ t=x))`.
All templates use only I/K/B/C/S (no `Φ`), are built from fixed combinator
trees, retain the original parameter `a`, and rely on the existing sort gate
plus rollback.  The infinity axiom introduces only a relation-style inductive
set; no PA `0`/`succ`/`nat_ind`, global functions or choice are brought in.

The Z3 proof library and CLI total step counts (including import replay):

```text
union.zp           binary union from pairing+union         479
power.zp           power set and a∈P(a)                    154
foundation.zp      foundation regularity and x∉x           315
infinity.zp        Ind existence, succ uniqueness, projections 358
omega.zp           omega existence/inductive/minimal/unique/independent 3763
omega_induction.zp separation-based induction for definable membership 5357
```

`union.zp` exports `binary_union_exists` (and the closed intermediate
`union_exists`), `power.zp` exports `power_self_mem` (with `power_exists`),
`foundation.zp` exports `no_self_membership` (with `foundation_regular`), and
`omega.zp` exports `omega_exists`, `omega_minimal`, `omega_inductive`,
`omega_unique`, `omega_independent`.  `omega_induction.zp` again applies
separation (to form `{x∈w : x∈a}`) and derives the induction principle for a
definable membership property; its comments document the schema pattern for an
arbitrary first-order formula φ(x) (substitute the φ term in the same
separation proof).  `examples/set/` contains clients for each Z3 module.

The main proof-authoring difficulties were normalization-shape bridges for the
separation template (`omega_exists` uses `generalize_as` over the normalized
body then `normalize`/`exists_intro`), repeated `inst` expansion of imported
inductive definitions (hence the large step counts for omega and induction),
and proving inductive successor closure using empty-set uniqueness and successor
uniqueness.  No new kernel rule, mode-checker change or macro was added in Z3.
ZF's axiom list is now complete; only ZFC choice (Z4) remains.

## 16. ZFC Z4: choice and the ZF/ZFC split (v0.22.0)

`ax_choice(f)` is available only in `Theory::Zfc` (the kernel's `require_zfc`
rejects PA and ZF before sort inference; the script rule table also marks it
ZFC-only and the import edge table forbids ZF scripts from importing ZFC-only
proofs).  Its fixed I/K/B/C/S template is

```text
(NonEmpty(f) ∧ Disjoint(f)) → ∃c ∀a (a∈f → ∃!x (x∈a ∧ x∈c))
```

with `NonEmpty(f) := ∀a (a∈f → ∃x(x∈a))`,
`Disjoint(f) := ∀a (a∈f → ∀b (b∈f → (a=b ∨ ¬∃x(x∈a∧x∈b))))`,
and `∃!x` expanded as `∃x(φ(x) ∧ ∀y(φ(y) → y=x))`.  The original `f` is
retained in both sides; no global choice function or unconditional selector is
introduced.  `choice.zp` first proves selector existence and shows how to trim a
selector to the union of `f` by separation (`selector_restrict_union`, ...).

Z4 proof library totals (including imports):

```text
ordered_pair.zp   Kuratowski pair existence + injectivity        4051
cartesian.zp      Cartesian product via power set/separation     8023
relation.zp       Rel/PairIn/Function/Dom/Range/Surjection + lemmas 9127
cantor.zp         diagonal set and no surjection A→P(A)          11801
choice.zp         selector existence and union trimming            992
choice_function.zp tagged disjoint fibers + recovered choice fn  26281
```

The ordered-pair module defines `KPair(a,b,p)` as the first-order membership
expansion of `{{a},{a,b}}` using singleton/pair formulas; `cartesian.zp`
constructs products inside `P(P(A∪B))`; `relation.zp` defines relations and
functions by `PairIn`, and `cantor.zp` proves no surjection from `A` onto a
power set using only ZF and separation (the diagonal set is formed from `A`).
`cantor_client.zp` (theory zf) and `cantor_zfc_client.zp` (theory zfc importing
the ZF proof) both pass without `ax_choice`.

For choice functions, `choice_function.zp` takes a family graph `F` mapping each
`i∈I` to a unique nonempty set `s∈A`, forms `U=⋃A` and a bounding box `I×U`,
separates each tagged fiber `T_i = {KPair(i,x) : x∈F(i)}` and the family `T`,
proves `NonEmpty(T)` and `Disjoint(T)` using KPair injectivity, applies
`ax_choice(T)` to obtain a selector, restricts it to valid tags by separation,
and proves the recovered `G` selects a unique `x∈F(i)` for every `i∈I`
(including the global membership clause).  The last uniqueness step uses the
selector's uniqueness on each fiber plus KPair injectivity.  The clients
`choice_client`, `choice_duplicate_fibers_client`, and
`choice_empty_index_client` are ZFC scripts reporting `ax_choice`; they show the
empty-index and duplicate-value schemas (schematic instantiations).  ZF replay
of `choice.zp`/choice clients fails by the ZFC-only rule/import permissions.

The hardest Z4 points were normal-form mismatches between generalized formulas
and fixed-template predicates in the fiber/selector/Concl proofs (handled with
exact normalized predicate terms and `fold_pred`/`normalize_term_eq`), the
Kuratowski coordinate case analysis, Cartesian-product membership bounds, and
the diagonal argument's function-value uniqueness.  No kernel mode-checker rule,
eta rule or new macro was added.

## 17. ZFC Z5: independent set catalog and index (v0.23.0)

The set library now has an independent generated catalog at
`library/set/catalog.json` and a generated user-facing theorem index at
`docs/set-library.md`; neither PA catalog scope is changed (the PA scopes still
exclude `library/set`).  `tools/build_set_catalog.py` replays every
`library/set/**/*.zp` source and records:

- the release header (`schema`, `release`, `status`, `scope`, extension status),
  toolchain fingerprint and summary counts;
- a `modules` table naming each source module, theory (`zf`/`zfc`), terms,
  public exports and independent clients (transitive example clients are
  computed from import closure);
- one entry per public export with its module, theory, readable proposition,
  canonical RPN, conservative primitive axiom footprint and exact DAG
  verification data (source/dependency digests, dependency node count, axiom
  footprint, step count, classical flag);
- a `fixed_axioms` table for all ten fixed set axioms, with theories/stage and
  positive/negative evidence references; the negative evidence checks concrete
  test functions (including the Z2 first-order whitelist/erasure/budget cases
  and Z4 ZF/PA choice/import rejection).

`tools/verify_set_catalog.py` re-runs the checker for each source once, compares
RPN, theory, step count, digests, exact DAG footprint and conservative axiom
list, verifies all 23 modules/39 public exports are covered without silent
omission, recomputes clients/terms, and checks every positive file and
negative test reference exists.  The generated index lists the 10 fixed axioms
with positive/negative evidence and all 39 exports grouped by directory with
statements, theory, steps, conservative axioms and clients.  The catalog reports
`status: released` for the Z0-Z4 core and `extension_status: in-progress` for
later omega arithmetic work.
