# ZetaProver (Rust)

**M4 · [Order and quotients](docs/math-order.md)** — 222 checked ZF exports in
20 modules: carrier-relative posets, complete lattices, well-founded induction,
order maps and [equivalence-relation quotients](examples/math/quotient_member.zp).

**M3 · [Relations and functions](docs/math-function.md)** — graph constructions,
composition of bijections, function spaces and [preimages of unions](examples/math/preimage_union.zp).

**M2 · [Set algebra and constructions](docs/math-set.md)** — 256 checked ZF
exports. [Distributivity](examples/math/distribute.zp) constructs the missing
intersection with a local witness, then uses one specialization of the law.
For generation, release checks and the Python interface see [math library](docs/math.md).

**Math library M1** — [127 ZF logic theorems](docs/foundation-library.md)
in 37 modules; usable from ZF and ZFC. For example, the [bounded member client](examples/foundation/ball_member.zp)
imports `Ball` and applies `ball_elim` with `specialize(@elim::ball_elim, a, x, @all, @member)`.
`P` is an import parameter, not a higher-order quantified variable.

```sh
python3 tools/search_library.py --theory zf --name bex_unique
cargo run -q -- check examples/foundation/ball_member.zp
python3 tools/build_foundation_catalog.py --verify
```

**Math library M0** — [composable definitions](docs/m0-definitions.md),
[specialization and local witnesses](docs/m0-macros.md), and JSON search:

```sh
python3 tools/search_library.py --theory pa --premise '(?a ?b →)' --premise '(?b ?c →)' --conclusion '?c'
python3 tools/search_library.py --name logic.imp_composition --parameters p q r --premise '((a b ∧) c →)' --conclusion d
```

Patterns match canonical RPN groups, not display text. `?` ignores one subtree;
`?name` shares a capture across fields. Use `--statement` for the entire tree,
or ordered `--premise` arguments and the final `--conclusion` after splitting
the outer implication chain. `--parameters` reverses matching: the listed library
atoms vary, and the query supplies concrete trees. This is syntactic search,
not sort checking, quantifier elimination or proof. Check each use by replay.

A formal theorem prover designed for **machine generation**, not human-facing
tactics.  Proofs are flat SSA-style traces.  Propositions are RPN trees.  The
kernel has no bound variables, no scopes, no unification-based proof search and
no tactic state; a surface `λx. body` is compiled away by bracket abstraction
before the kernel sees it.

> **Status: v0.28.0 — PA-Core 1.0 released; PA-NumberTheory 1.0 in progress; ZFC Z0–Z5 implemented (ZF/ZFC axiom lists complete; independent set catalog/index released); ZF math libraries M0–M4 published (foundation M1 127, set M2 256, function M3 283 and order M4 222 exports).** The PA kernel/vocabulary, PA scripts, RPN and primitive step counts are unchanged.  v0.18.0 added a theory-scoped kernel switch (`theory pa|zf|zfc`, `Theory::{Pa,Zf,Zfc}`, `Ty::Set`), set-theory quantifiers over `Set` and membership `∈ : Set → Set → Prop`.  v0.19.0 (ZFC Z1) added extensionality `ax_ext`, empty set `ax_empty` and pairing `ax_pair`; v0.20.0 (ZFC Z2) added mode-checked separation `ax_sep` and replacement `ax_repl`; v0.21.0 (ZFC Z3) added union, power set, infinity and foundation; v0.22.0 (ZFC Z4) added the ZFC-only choice axiom, ordered pairs/Cartesian products/functions, the ZF Cantor theorem and tagged-fiber choice functions; v0.23.0 (ZFC Z5) releases the independent set catalog and generated theorem index with fixed-axiom evidence.  ZF/ZFC axiom lists are complete; this is not a metatheoretic independence proof. PA-Core has 123 modules, 145 closed exports and 118 clients. B1 NumberTheory families are checked and listed in [docs/pa-number-theory.md](docs/pa-number-theory.md); B2 existence and uniqueness are checked, while B2 remainder properties and B3-B5 remain open. The scoped catalog is separate from the frozen PA-Core catalog.
>
> ```text
> ∀n. natp n → natp n
> ∀n. natp n → n + 0 = n
> ∀n. natp n → 0 + n = n
> ∀n. natp n → ∀m. natp m → n + m = m + n
> ∀n. natp n → ∀m. natp m → n * m = m * n
> ∀n. natp n → ∀m. natp m → (n < m ∨ n = m ∨ m < n)
> ```
>
> The kernel is untyped as an AST but **sort-checked** at the theorem boundary.
> It has universal generalization (`forall_intro`) over admissible arbitrary
> parameters and Hilbert deduction (`assume` / `deduct` / `close`) with explicit,
> immutable hypothesis sets — no Gentzen context.  The surface language supports
> `λx. body`, compiled by bracket abstraction into `I/K/B/C/S/Φ`, and real proof
> terms stay flat: no tactic state, no goal stack, no mutable context.
>
> Kernel additions since the M3 milestone were all logic or Peano schemas,
> never arithmetic shortcuts: existential and order axioms (v0.10.0),
> subtraction and disjunction (v0.11.0), multiplication (v0.14.0), the
> constructively primitive conjunction `∧`, and one opt-in classical axiom
> `ax_lem` (v0.15.0).  Every
> theorem in the library is derived from those.  See
> [`docs/pa-core.md`](docs/pa-core.md) for the coverage of A0–A8 and
> [`docs/pa-library.md`](docs/pa-library.md) for the full theorem list.

```console
$ cargo run -q -- check examples/plus_0_0.zp
✓ examples/plus_0_0.zp: 13 steps in 79.25µs
  ⊢ ((0 + 0) = 0)
  rpn: ((0 0 +) 0 =)

$ cargo run -q -- check examples/universal_identity.zp
✓ examples/universal_identity.zp: 8 steps in 41.10µs
  ⊢ ∀n. (natp(n) → natp(n))
  rpn: ((→ natp natp Φ) ∀)

$ cargo run -q -- check examples/plus_zero_universal.zp
✓ examples/plus_zero_universal.zp: 21 steps in 122.40µs
  ⊢ ∀n. (natp(n) → ((n + 0) = n))
  rpn: ((→ natp (= (+ 0 C) I Φ) Φ) ∀)

$ cargo run -q -- check examples/zero_plus_universal.zp
✓ examples/zero_plus_universal.zp: 52 steps in 3.59ms
  ⊢ ∀n. (natp(n) → ((0 + n) = n))
  rpn: ((→ natp (= (0 +) I Φ) Φ) ∀)

$ cargo run -q -- check examples/zero_plus_universal_short.zp
✓ examples/zero_plus_universal_short.zp: 47 steps in 3.85ms
  ⊢ ∀n. (natp(n) → ((0 + n) = n))
  rpn: ((→ natp (= (0 +) I Φ) Φ) ∀)
```

---

## Quick start

```console
cargo run -q -- check examples/plus_0_0.zp                  # 0 + 0 = 0
cargo run -q -- check examples/one_plus_0.zp -v             # (succ 0) + 0 = succ 0
cargo run -q -- check examples/universal_identity.zp        # M1
cargo run -q -- check examples/plus_zero_universal.zp       # M2 (macro form)
cargo run -q -- check examples/plus_zero_universal_primitive.zp
cargo run -q -- check examples/zero_plus_universal.zp -v    # M3 induction
cargo run -q -- check examples/zero_plus_universal_short.zp # M3 with λ + macros
cargo run -q -- check examples/double_reflexivity.zp         # ∀n. n + n = n + n
cargo run -q -- check examples/not_false.zp                  # ¬False
cargo run -q -- check examples/double_negation_intro.zp      # P → ¬¬P
cargo run -q -- check examples/succ_separation.zp            # Peano separation
cargo run -q -- check examples/imported_zero.zp              # checked import
cargo run -q -- inline examples/library/beta_import_lambda_transport.zp -o /tmp/standalone.zp
cargo run -q -- check /tmp/standalone.zp                     # import-free, equivalent proof
cargo run -q -- check examples/exists_zero.zp                # ∃n. n = 0
cargo run -q -- check examples/exists_elim.zp                # (∃n. n=0) → (∃n. 0=n)
cargo run -q -- check examples/iff_intro.zp                  # natp 0 = natp (I 0)
cargo run -q -- check examples/order_basics.zp               # x < succ x
cargo run -q -- check examples/order_sugar.zp                # 1 ≥ 0 via surface sugar
cargo run -q -- check examples/set/forall_exists_refl.zp     # ZFC Z0: ∀x ∃y (y=x)
cargo run -q -- check examples/set/ex_elim_mem.zp --json     # ZFC Z0 with theory/used_axioms JSON
cargo run -q -- check library/set/empty_unique.zp            # ZFC Z1: empty-set uniqueness
cargo run -q -- check examples/set/empty_chain_client.zp     # ZFC Z1: import + ∃e Empty(e)
cargo run -q -- check library/set/intersection.zp            # ZFC Z2: separation -> intersection
cargo run -q -- check library/set/russell.zp                 # ZFC Z2: no universal set
cargo run -q -- check library/set/replacement_singleton.zp   # ZFC Z2: replacement -> singleton image
cargo run -q -- check library/set/union.zp                   # ZFC Z3: union
cargo run -q -- check library/set/power.zp                   # ZFC Z3: power set
cargo run -q -- check library/set/foundation.zp              # ZFC Z3: foundation/x∉x
cargo run -q -- check library/set/omega.zp                   # ZFC Z3: ω construction
cargo run -q -- check library/set/cantor.zp                  # ZFC Z4: ZF Cantor theorem
cargo run -q -- check examples/set/choice_client.zp          # ZFC Z4: choice client (ax_choice)
cargo run -q -- check library/set/choice_function.zp         # ZFC Z4: tagged-fiber choice function
python3 tools/build_set_catalog.py                           # regenerate library/set/catalog.json + docs/set-library.md
python3 tools/verify_set_catalog.py library/set/catalog.json # verify 39 exports/23 sources/10 fixed axioms
cargo run -q -- check examples/plus_0_0.zp --json           # machine-readable trace
cargo run -q -- rules                                       # the rule/action vocabulary
cargo run -q -- rules --theory zf                            # theory-filtered vocabulary
cargo test                                                  # kernel + sorts + parser + macros + CLI
```

The binary can read a script from stdin with `-`:

```console
cat examples/plus_0_0.zp | cargo run -q -- check -
```

The trusted kernel is also usable directly as a library:

```rust
use zeta_core::Kernel;

let mut k = Kernel::new();
let c = k.consts();
let zero_is_nat = k.ax_natp_0().unwrap();       // ⊢ natp 0
assert_eq!(k.rpn(zero_is_nat.prop()), "(0 natp)");

let plus0 = k.ax_plus_0().unwrap();             // ⊢ ∀x. natp x → x + 0 = x
let pred = k.plus_zero_pred();                  // the predicate body P
let inst = k.ax_forall_inst(pred, c.zero).unwrap(); // ⊢ (∀P) → P 0
let p0 = k.mp(&plus0, &inst).unwrap();          // ⊢ P 0
assert_eq!(k.rpn(p0.prop()), "(→ natp (= (+ 0 C) I Φ) 0 Φ)");
```

Every `Thm` comes out of a kernel rule.  The full direct proofs are in
[`crates/zeta-core/tests/plus_zero.rs`](crates/zeta-core/tests/plus_zero.rs),
[`crates/zeta-core/tests/universal.rs`](crates/zeta-core/tests/universal.rs) and
[`crates/zeta-core/tests/induction.rs`](crates/zeta-core/tests/induction.rs).

---

## Theory declarations and ZFC Z0

A script may declare its background theory before any other statement:

```text
theory pa       # default; Nat domain, all arithmetic axioms
theory zf       # Set domain + ∈; PA-only constants/Φ disabled; classical allowed by default
theory zfc     # as ZF (choice axiom arrives in Z4; ZFC is not complete in Z0)
```

`Kernel::with_theory(Theory::Zf)` and `Session::with_theory(Theory::Zfc)` select
the same theory in the library API; `Kernel::new`, `Default` and the old GVN
entry stay PA.  In ZF/ZFC `∀`/`∃` range over `Set`, `∈` has signature
`Set → Set → Prop`, and `0`, `succ`, `+`, `*`, `natp`, `≤`, `<`, `-` and `Φ` are
rejected by the sort gate rather than becoming free parameters.  PA keeps `∈`
as an ordinary parameter name, so old PA scripts are unaffected.

Quantifier rules explicitly pin their eigenparameter/witness to the current
domain in the same sort transaction as the conclusion check (including constant
predicates such as `K P`), and GVN cannot bypass that check.  Imports follow the
theory edge table PA→PA, ZF→ZF, ZFC→ZF/ZFC, validated from the current source
file's declaration before the cache is consulted; cache keys include declared
theory, caller theory, classical permission, source and bindings.  Set scripts
allow `ax_lem` by default; PA keeps the opt-in `classical` gate.

Set-script JSON adds `theory`, `stage` and a sorted/deduplicated conservative
`used_axioms` list; PA JSON stays in its old schema.  `zetaprover batch` pools
sessions by theory, and `zetaprover rules --theory pa|zf|zfc` filters the
advertised vocabulary and marks the implemented stage.  Z0 examples live in
[`examples/set/`](examples/set/) (`forall_exists_refl.zp`,
`forall_exists_imp_mem.zp`, `ex_elim_mem.zp`) and use no set-specific axiom.

ZFC Z1 adds three fixed-template axioms available only in ZF/ZFC:

```text
ax_ext(a, b)   ⊢ (∀x (x ∈ a = x ∈ b)) → a = b
ax_empty()     ⊢ ∃e ∀x (x ∈ e → False)
ax_pair(a, b)  ⊢ ∃p ∀x (x ∈ p = (x = a ∨ x = b))
```

`library/set/` builds the first closed consequences (`logic/or_idem.zp`,
`empty_unique.zp`, `empty_exists_unique.zp`, `pair_unique.zp`,
`singleton_exists.zp`, `singleton_unique.zp`, `subset_antisym.zp`), and
`examples/set/` clients import and instantiate those theorems instead of
copying proofs.  `library/set/` is outside the PA catalog scopes.  ZFC Z5
releases an independent set catalog and generated theorem index:
[library/set/catalog.json](library/set/catalog.json) registers all 23 set
sources and 39 public exports with theory (ZF/ZFC), canonical RPN, conservative
primitive axiom footprint, exact DAG/digests, terms and independent clients;
[docs/set-library.md](docs/set-library.md) is generated by
`tools/build_set_catalog.py` and lists all ten fixed set axioms with positive
and negative evidence plus every export grouped by directory.
`tools/verify_set_catalog.py` audits the catalog and fixed-axiom evidence without
changing the PA catalog scopes.  The Z0–Z4 core is released; later omega
arithmetic extensions remain in progress.

ZFC Z2 adds mode-checked separation and replacement:

```text
ax_sep(a, P)   ⊢ ∃b ∀x (x∈b ↔ (x∈a ∧ P(x)))
ax_repl(a, R)  ⊢ (∀x∈a ∃!y R(x,y)) → ∃b ∀y (y∈b ↔ ∃x∈a R(x,y))
```

A trusted checker (`crates/zeta-core/src/mode.rs`) accepts only first-order
definable predicates/relations via restricted I/K/B/C/S head reduction and a
whitelist; it pre-scans all original free parameters (including K-erased
arguments), applies predicates to fresh internal Set atoms, uses an explicit
work stack with 10,000-node and 10,000-reduction budgets, rejects with
`NotFirstOrder`/`ModeBudgetExceeded`, and rolls sort state back on failure.
`library/set/intersection.zp` proves binary intersection existence,
`russell.zp` proves there is no universal set, and
`replacement_singleton.zp` uses `Pair(x,x,y)` uniqueness to construct singleton
images.  Clients are in `examples/set/`.

ZFC Z4 adds the ZFC-only choice axiom:

```text
ax_choice(f) ⊢ (NonEmpty(f) ∧ Disjoint(f)) →
                 ∃c ∀a∈f ∃!x (x∈a ∧ x∈c)
```

The ZF library defines Kuratowski ordered pairs and proves coordinate
uniqueness (`ordered_pair.zp`), constructs Cartesian products from power set
and separation (`cartesian.zp`), defines relations/functions/domain/range/
surjection (`relation.zp`), and proves Cantor's no-surjection theorem by diagonal
separation (`cantor.zp`, replayed in ZF and imported by ZFC clients without
`ax_choice`).  In ZFC, `choice.zp` proves selector existence/union trimming and
`choice_function.zp` constructs tagged pairwise-disjoint fibers, applies
`ax_choice`, and recovers a choice function selecting a unique element per
nonempty family value; `examples/set/choice_client.zp` and the duplicate/empty
index clients report `ax_choice`, while ZF rejects the rule/import.  No global
choice symbol or unconditional selector is introduced.

ZFC Z3 completes the ZF axiom list with four fixed templates:

```text
ax_union(a)       ⊢ ∃u ∀x (x∈u ↔ ∃y∈a (x∈y))
ax_power(a)       ⊢ ∃p ∀x (x∈p ↔ x⊆a)
ax_infinity()     ⊢ ∃i Ind(i)
ax_foundation(a)  ⊢ (∃x (x∈a)) → ∃x∈a ¬∃y (y∈x ∧ y∈a)
```

where `Ind(i)` contains an empty set and is closed under the relation-style
`Succ(x,s) := ∀t (t∈s ↔ (t∈x ∨ t=x))`, and `x⊆a` is expanded pointwise.  The
library proves binary union (`union.zp`), power self-membership (`power.zp`),
regularity and `∀x x∉x` (`foundation.zp`), an inductive set and successor
uniqueness (`infinity.zp`), the least inductive `ω` derived by separation
(`omega.zp`: existence, inductivity, minimality, uniqueness, independence), and
separation-based induction for definable membership properties
(`omega_induction.zp`), with clients in `examples/set/`.  ZF is complete at the
axiom-list level; ZFC choice and the ZF/ZFC split remain open (Z4).

---

## PA-Core 1.0

`library/` is a Peano arithmetic library built on the kernel, not a special
mode of it.  A module is an ordinary checked `.zp` file; importing it replays
and re-checks it in the importer's kernel.

```text
library/logic/          implication, conjunction, disjunction, quantifiers,
                        classical layer
library/nat/basic/      successor, case analysis, predecessor
library/nat/add/        zero, recursion, commutativity, associativity, cancellation
library/nat/order/      linear order, trichotomy, decidability, monotonicity
library/nat/sub/        truncated subtraction and its order adjunction
library/nat/mul/        commutative semiring, order theory, cancellation, zero factors
library/nat/induction/  strong/offset/interval induction, bounded search, least element
examples/library/       client proofs that only import, never copy proof bodies
```

What the release covers:

- 123 modules and 145 closed exports, listed in
  [`docs/pa-library.md`](docs/pa-library.md) and machine-readable in
  [`library/catalog.json`](library/catalog.json);
- 118 client proofs in `examples/library/` that instantiate the modules at
  compound terms (`(a+b)+(c+d)`, `(a+b)*(c+d)`, `a-(b+c)`, ...), at predicates
  (strong induction, bounded search, least element) and at classical theorems;
- constructive by default: the six `classical_*` exports live in modules that
  declare `classical` and are rejected by constructive importers;
- no arithmetic axiom was added for any library theorem.  The kernel gained one
  logic rule set (`∧`, `ax_and_intro` / `ax_and_left` / `ax_and_right`) while
  the library was built.

Arithmetic statements use relativised quantifiers: `∀ᴺx. P` is
`∀x. natp x → P x`, and `∃ᴺx. P` is `∃x. natp x ∧ P x`.  A witness therefore
always carries its `natp` conjunct:

```console
$ cargo run -q -- check examples/library/plus_four_rearrange.zp
✓ examples/library/plus_four_rearrange.zp: 1012 steps in 21.26ms
  ⊢ (natp(a) → (natp(b) → (natp(c) → (natp(d) →
      (((a + b) + (c + d)) = ((a + c) + (b + d)))))))
```

Instantiating a library theorem is ordinary flat proving: `import` the module,
`inst` it at a term, `mp` the guards.  The catalog is generated by replay, not
maintained by hand, and verification re-checks every entry:

```console
python3 tools/build_pa_catalog.py   # regenerate library/catalog.json + docs/pa-library.md
python3 tools/verify_pa_catalog.py  # 145 entries: exact RPN, closed, digests, DAG footprint
python3 tools/replay_all.py library/set/cantor.zp  # single batch, files or directories
python3 tools/replay_all.py         # whole corpus once, plain checks
python3 tools/replay_all.py --gvn   # faster single batch, no comparison with plain checks
python3 tools/replay_all.py --gvn -j 8  # up to eight independent Rust batch processes
python3 tools/verify_session.py --all-modes examples/m0  # optional session regression
```

`-j N` also works with ordinary replay and `--all-modes`. Default `-j 1`
preserves the single batch. Each process has its own arena and sort state;
use fewer jobs on memory-limited machines, especially without GVN.

For bulk migration, `python3 tools/rewrite_proofs.py library` previews changes.
Add `--write` to stage the cataloged modules and require identical final RPN
and primitive counts before overwriting. Rebuild affected catalogs afterwards.

For new generators, the [Python DSL](docs/python-dsl.md) uses `@theory('zf')`
and `with` blocks for theorems, assumptions and witnesses. It emits ordinary
flat scripts for the native checker, optionally with independent import clients.
Generators share `tools/zp_proof.py` for single-use application chains and
paired witness scopes. Unpublished intermediate names may disappear;
the migrator protects catalog steps and named references within the repository.

Each catalog entry pins the export's exact primitive dependency footprint, so
"which axioms does this theorem use" is answered from the proof DAG rather than
from a hand-written list.  `docs/pa-core.md` maps the library onto the A0–A8
release plan and describes the classical gate.

---

## False and negation

`False` is a proposition; `(P ¬)` is surface syntax for `(P False →)`. Negation
introduction and contradiction use the existing flat proof rules:

```text
term P = (0 natp)
h = assume($P)
not_p = assume(($P ¬))
contradiction = mp(@h, @not_p)
double_negation = deduct(@contradiction, ($P ¬))
result = deduct(@double_negation, $P)
check ($P (($P ¬) ¬) →)
```

This proves `P → ¬¬P` in five primitive steps. To derive a proposition Q from
a contradiction, apply `ax_false_elim(Q)` with `mp`. Every open hypothesis is
retained until explicitly discharged. Bare `¬` can also be composed with
predicates and used in lambda bodies; the kernel only sees combinators and
implication. No classical double-negation-elimination axiom is assumed.

```console
cargo run -q -- check examples/not_false.zp
cargo run -q -- check examples/double_negation_intro.zp --json
cargo test
```

Deep display trees are checked iteratively before interpretation. Trees deeper
than 128 levels or exceeding the 20,000-node view budget use an iterative
structural renderer; deep quantifiers stay as applications. The 2,000-level
display regression passes with the default test-thread stack.

## The calculus

### Terms are RPN application trees

A term is an atom (`0`, `+`, `natp`, `Φ`, …) or a curried application with an
atomic head.  The textual form is postfix: **arguments first, operator last**.

```text
0                        the atom 0
(0 0 +)                  0 + 0
((0 0 +) 0 =)            (0 + 0) = 0
(0 succ)                 succ 0, written succ(0) by the display layer
(→ natp A Φ)             Φ applied to →, natp, A
```

A list `(t1 ... tn)` denotes `tn(t1, ..., t_{n-1})`.  Application is curried, so
applying a compound term extends its argument spine:

```text
(→ natp A Φ)              = Φ → natp A
(0 (→ natp A Φ))          = (Φ → natp A) applied to 0
                          = (→ natp A 0 Φ)     -- same term, flattened
```

Terms are hash-consed: structurally equal terms are the *same* `TermId`, so the
kernel's structural equality check is an O(1) integer comparison.

### Propositions are terms

There is no separate proposition datatype.  A proposition is a term of the
conventional shape:

```text
(a b =)        a = b
(p q →)        p → q
(p ∀)          ∀x. p x
```

### Sort checking without tags

There are still no `term`/`unop`/`binop` tags, but every proposition stored in a
theorem is reconstructed against the intended simply typed signature
environment, and an ill-sorted instance is rejected at the kernel boundary:

```text
False : Prop
0 : Nat                     succ : Nat -> Nat
+ : Nat -> Nat -> Nat       natp : Nat -> Prop
= : A -> A -> Prop          → : Prop -> Prop -> Prop
∀ : (D -> Prop) -> Prop      D = Nat in PA, Set in ZF/ZFC
∈ : Set -> Set -> Prop      built-in in ZF/ZFC; parameter in PA
I : A -> A                  K : A -> B -> A
B : (B -> C) -> (A -> B) -> A -> C
C : (A -> B -> C) -> B -> A -> C
S : (A -> B -> C) -> (A -> B) -> A -> C
Φ : (A -> B -> Prop) -> (Nat -> A) -> (Nat -> B) -> Nat -> Prop  (PA only)
```

So `natp (natp 0)` and `succ (natp 0)` are rejected, while the AST remains
untagged.  Every non-reserved atom is a *parameter*: an admissible arbitrary
value with one persistent sort per kernel.  See
[docs/design.md](docs/design.md) for the design and
[docs/trust.md](docs/trust.md) for the soundness argument.

### Point-free quantification

There are no bound variables.  A predicate is a function term; `∀ p` means
"for all `x`, `p x`".  The combinators are

```text
I x         = x
K x y       = x
B f g x     = f (g x)
C f x y     = f y x
S f g x     = f x (g x)
Φ f g h x   = f (g x) (h x)      -- APL-style fork
```

The three milestone encodings are:

```text
M1   P_id = Φ(→, natp, natp)          = (→ natp natp Φ)
     goal = (P_id ∀)                  = ((→ natp natp Φ) ∀)
     displays as                       ∀n. natp n → natp n

M2   G = (+ 0 C)                      λn. n + 0
     A = (= G I Φ)                    λn. G n = I n
     P = (→ natp A Φ)                 λn. natp n → A n
     goal = (P ∀)                     = ((→ natp (= (+ 0 C) I Φ) Φ) ∀)
     displays as                       ∀n. natp n → n + 0 = n

M3   zp = (0 +)                       λn. 0 + n
     p  = (= zp I Φ)                  λn. 0 + n = n
     step_body = (→ p (B p succ) Φ)   λn. p n → p (succ n)
     step_pred = (→ natp step_body Φ) λn. natp n → (p n → p (succ n))
     target_pred = (→ natp p Φ)       λn. natp n → p n
     goal = (target_pred ∀)           = ((→ natp (= (0 +) I Φ) Φ) ∀)
     displays as                       ∀n. natp n → 0 + n = n
```

> **Notation note.**  Earlier drafts of `GOAL.md` / `SPEC.md` wrote the M1
> predicate as `(→ natp natp I Φ)`.  As an RPN tree that is
> `Φ(→, natp, natp, I)`, the *instance* of `P_id` at `I`; it unfolds to
> `natp I → natp I` and is ill-sorted.  The canonical tree for the prose target
> is `((→ natp natp Φ) ∀)`, which is what the example checks.  Both documents
> now use the corrected predicate.

### Universal generalization

`forall_intro(p, x, @p_x)` turns a derivation of `p x` into a derivation of
`∀p`.  `x` must be an ordinary parameter atom, must not be a reserved constant
(`0`, `succ`, …), must not occur in `p`, and must not occur in any undischarged
hypothesis.  The sort gate forces `p : D → Prop` and the kernel explicitly
constrains `x : D` (`D = Nat` in PA, `Set` in ZF/ZFC) in the same transaction.
This is the minimum universal pipeline; no Gentzen context is introduced.

### Hilbert deduction with explicit hypothesis sets

M3 needs assumptions.  Every derivation node carries an immutable hypothesis
set `Γ`, so the proof remains a flat DAG:

```text
assume(P)          {P} ⊢ P
deduct(@d, H)      Γ ∪ {H} ⊢ Q   ⟹   Γ ⊢ H → Q
close(d)           Γ ⊢ P         ⟹   ⊢ P       only when Γ = ∅
```

`mp`, `rewrite` and `rewrite_at` union the hypothesis sets of their premises.
There is no mutable context, goal stack or tactic state.  The script executor
rejects a proof whose final derivation is open, and the JSON trace reports the
hypothesis set of every step.

```text
h_natp = assume((x natp))                    # ⊢ natp x        [open: natp x]
h_ih   = assume((x $p))                      # ⊢ p x           [open: p x]
...
step_body_thm = deduct(@p_sx_thm, (x $p))    # ⊢ p x → p (succ x)   [open: natp x]
step_at_x     = deduct(@step_body_thm, (x natp))
```

The full M3 proof is in
[`examples/zero_plus_universal.zp`](examples/zero_plus_universal.zp).

### Lambda surface syntax and bracket abstraction

A predicate can be written with a binder:

```text
term p = λn. ((0 n +) n =)        # λn. 0 + n = n
```

The parser elaborates it by bracket abstraction into the kernel's point-free
combinator term:

```text
p = Φ(=, (+ 0), I)                 # (= (0 +) I Φ) in RPN
```

The abstraction rules are:

```text
[x] x          = I
[x] M          = K M                       if x ∉ M
[x] (M N)      = C ([x] M) N               if x ∈ M, x ∉ N
[x] (M N)      = B M ([x] N)               if x ∉ M, x ∈ N
[x] (M N)      = S ([x] M) ([x] N)       if x ∈ M, x ∈ N
```

`Φ` is the APL-style fork.  The elaborator also η-reduces `B M I` to `M`, but
only after a read-only sort query confirms that `M` is actually a function.
Without that check, `λx. 0 x` would silently become the constant `0`; now it
stays `B 0 I` and the sort gate rejects the ill-typed application.

Bound variables are compiled to **unregistered** atoms: a free atom with the
same textual name is a different `AtomId`, so `λx. x#0` is
`K (x#0)` rather than the identity function.

`S` is polymorphic, so repeated variables work at Nat, Prop and function sorts.
`Φ` remains a specialized Nat-to-Prop optimization, selected only when a
read-only sort query establishes both sorts. Unknown sorts use `S`. Application
heads are recovered by atom identity, preserving fresh binders in nested lambdas.

For example, the following three source steps prove `∀n. n + n = n + n`:

```text
term p = λn. ((n n +) (n n +) =)
refl = ax_eq_refl((x x +))
instance = fold_pred(@refl, $p, x)
result = forall_intro($p, x, @instance)
check ($p ∀)
```

Run `cargo run -q -- check examples/double_reflexivity.zp --json`

### Peano successor separation

The kernel exposes checked successor separation schemas:

```text
ax_succ_ne_zero()       : (succ 0 = 0) → False
ax_succ_injective(x, y) : (succ x = succ y) → x = y
```

The executable [succ_separation.zp](examples/succ_separation.zp) checks both
schemas while ending in the closed nonzero theorem.
[library_param.zp](examples/library_param.zp) exports injectivity as a *schema*
with free parameters `x` and `y`; [succ_cancel_imported.zp](examples/succ_cancel_imported.zp)
instantiates it with `import inj = "library_param.zp" (x := 0, y := (0 succ))`
and turns it into a closed cancellation implication with `mp` and `deduct`.
These are equality negations, since `succ 0 → False` would be ill-sorted in the
fixed calculus.

### Nat closure for addition

`ax_natp_plus(x, y) : natp x → natp y → natp (x + y)` is a checked closure
schema. It keeps compound sums such as `a + b` inside the Nat fragment, so
`plus_zero` and `plus_succ` can be instantiated on them when the arithmetic
library grows. The kernel-level shape is pinned by
[`tests/arithmetic_closure.rs`](crates/zeta-core/tests/arithmetic_closure.rs).

### Checked library imports

A proof can replay another `.zp` file in the same kernel with:

```text
import zero = "plus_0_0.zp"
sym = ax_eq_sym((0 0 +), 0)
result = mp(@zero, @sym)
```

Imports are untrusted file orchestration only: the imported script is parsed and
executed again, every primitive step is checked, its final derivation must be
closed, and no `Thm` field crosses a file boundary. Nested imports resolve
relative to their containing file and are bounded to 32 levels. The imported
primitive trace is included in `--verbose` and `--json` output;
`examples/imported_zero.zp` shows the replayed `ax_S` / `ax_I` / `ax_Phi`
expansion, and `λn. n + n` elaborates to `S + I` while the compact M3 terms keep
their existing 47-step trace.

One file is a library module, so a single import exposes all of its content:

| reference | meaning |
|-----------|---------|
| `@lib` | the file's final (closed) theorem |
| `@lib::step` | every named step, including open `assume` derivations |
| `@lib::nested` | a nested import's conclusion, recursively qualified |
| `$lib::term` | every `term` definition of the file |
| `$lib::param` | the file's private parameter atom |

[library_multi.zp](examples/library_multi.zp) publishes a closed theorem, a term
definition and an open derivation in three steps;
[library_use.zp](examples/library_use.zp) uses all of them and discharges the
open one with `deduct`.

Parameters are private to the import.  A free atom of an imported file is not
the caller's atom of the same spelling: it is interned as a distinct atom,
displayed `param@lib` and addressed as `$lib::param`.  Before v0.13.0 the shared
parameter table meant that loading a lemma which used `a` at `Nat` pinned the
caller's `a`, so a later `a` at `Prop` was rejected - and the other way round.
The regression is covered by `imported_parameters_get_a_private_atom_namespace`.

`(param := term)` instantiates a schema at import time:

```text
import inj = "library_param.zp" (x := 0, y := (0 succ))
```

The binding is elaborated in the importing scope and the whole file is replayed,
so the instance is re-checked from the axioms; a binding that matches no free
parameter (or names a reserved constant) is rejected.
[library_param_use.zp](examples/library_param_use.zp) imports the same file
twice with different substitutions and gets two independent theorems.

Within a root check the replay key includes the resolved parent directory,
file name, source text, substitutions and theory/classical permissions. Reused steps
stay in the trace with an `import/cached/` rule prefix, so audit output is still
complete.  The cache never serializes a theorem and never skips a rule for an
instance it has not already checked; it is per process, because a cross-run
cache would be a proof-certificate format rather than an import optimization.

### Inlining imports into a standalone proof

`zetaprover inline <FILE> [-o <OUTFILE>]` rewrites imports into the imported
proof code itself, so the output contains no `import` lines and can be checked
without the dependency files. Nested imports are expanded recursively, imported
steps and terms are renamed to avoid collisions, private parameters get fresh
shared atom names, `(param := term)` substitutions are applied (including
`beta(...)` normal forms and their `__beta_param` evidence). Each module must
end in a closed theorem satisfying its own target before its local `check`
is omitted. The root `check` is preserved. The inliner is untrusted tooling;
the output still has to pass ordinary `check`.

The `exfalso(@false, P)` macro packages False elimination, while
`deduct_mp(@premise, @implication, H)` packages the common
`mp`-then-`deduct` cancellation pattern and expands to exactly those two
primitive steps.

The full lambda + macro M3 proof is
[`examples/zero_plus_universal_short.zp`](examples/zero_plus_universal_short.zp):
18 source steps, 47 primitive checked steps, same theorem.

---

## Proofs are flat traces

A proof is a sequence of named rule applications.  Every step refers only to
earlier steps.  There is no nesting and no control flow.

```text
term G  = (+ 0 C)
term A  = (= $G I Φ)
term P  = (→ natp $A Φ)
term G_x = (x $G)
...
plus0 = ax_plus_0()
px = instantiate_mp(@plus0, $P, x)     # macro: ax_forall_inst + mp
u1 = unfold_phi(@px, →, natp, $A, x)   # macro: ax_Phi + rewrite
...
goal = forall_intro($P, x, @px_folded)
check ((→ natp (= (+ 0 C) I Φ) Φ) ∀)
```

The full M2 proof is in
[`examples/plus_zero_universal.zp`](examples/plus_zero_universal.zp) (macro
form) and
[`examples/plus_zero_universal_primitive.zp`](examples/plus_zero_universal_primitive.zp)
(hand-expanded primitive form).  A test asserts that both produce identical
checked traces.  The primitive M2 trace is:

| # | step | rule | result |
|---|------|------|--------|
| 1 | `plus0` | `ax_plus_0` | `∀P` |
| 2 | `px_inst` | `ax_forall_inst` | `(∀P) → P x` |
| 3 | `px` | `mp` | `P x` |
| 4 | `u1_eq` | `ax_Phi` | `P x = (natp x → A x)` |
| 5 | `u1` | `rewrite` | `natp x → A x` |
| 6 | `u2_eq` | `ax_Phi` | `A x = (G x = I x)` |
| 7 | `u2` | `rewrite` | `natp x → (G x = I x)` |
| 8 | `c_eq` | `ax_C` | `G x = x + 0` |
| 9 | `u3` | `rewrite` | `natp x → (x + 0 = I x)` |
| 10 | `u4_eq` | `ax_I` | `I x = x` |
| 11 | `u4` | `rewrite` | `natp x → (x + 0 = x)` |
| 12 | `phi_p` | `ax_Phi` | `P x = (natp x → A x)` |
| 13 | `phi_a` | `ax_Phi` | `A x = (G x = I x)` |
| 14 | `i_eq` | `ax_I` | `I x = x` |
| 15 | `eq2` | `rewrite` | `P x = natp x → (G x = I x)` |
| 16 | `eq3` | `rewrite` | `P x = natp x → (x + 0 = I x)` |
| 17 | `eq4` | `rewrite` | `P x = (natp x → (x + 0 = x))` |
| 18 | `sym` | `ax_eq_sym` | `(P x = unfolded) → (unfolded = P x)` |
| 19 | `fold` | `mp` | `unfolded = P x` |
| 20 | `px_folded` | `rewrite` | `P x` |
| 21 | `goal` | `forall_intro` | `∀P` |

`examples/plus_0_0.zp` proves `0 + 0 = 0` in 13 steps;
`examples/one_plus_0.zp` proves `succ 0 + 0 = succ 0` in 21 steps, including a
derivation of `natp (succ 0)` from the quantified successor axiom.  The nonzero
instance remains the M2 regression test.

`examples/zero_plus_universal.zp` (52 steps) is the first proof with a real
induction.  Its skeleton is:

| stage | steps |
|-------|-------|
| base `0 + 0 = 0` | `ax_plus_0`, `ax_forall_inst`, `mp`, `Φ`/`C`/`I` unfolding, then fold into `p 0` |
| open the step | `assume(natp x)`, `assume(p x)` |
| use the IH | unfold `p x` to `0 + x = x`; `ax_plus_succ(0, x)` gives `0 + succ x = succ (0 + x)`; `rewrite` by the IH |
| close the step | fold into `p (succ x)`, `deduct` twice, fold into `step_pred x`, `forall_intro` |
| induction | `ax_nat_ind(p)`, `mp` with the base, `mp` with the step |

The lambda + macro form
([`examples/zero_plus_universal_short.zp`](examples/zero_plus_universal_short.zp))
uses 18 source steps and 47 primitive checked steps for the same theorem:
`λ n. ...` definitions, `unfold_pred` / `fold_pred` around the base and step,
and `nat_ind` for the final induction.

---

## The kernel

The trusted core lives in [`crates/zeta-core`](crates/zeta-core) and has no
dependencies.  It exposes these inference rules:

```text
mp(@P, @P_implies_Q)             from Γ₁ ⊢ P and Γ₂ ⊢ P → Q, derive Γ₁ ∪ Γ₂ ⊢ Q
congr(@a_eq_b, x)                from a = b, derive a x = b x
congr_fun(@a_eq_b, f)            from a = b, derive f a = f b
rewrite(@a_eq_b, @thm)           rewrite the first occurrence of the equation's LHS
rewrite_at(@a_eq_b, @thm, (0 1)) rewrite the subterm at an explicit application path
forall_intro(p, x, @p_x)         generalize over a fresh parameter x
ex_elim(p, x, q, @∃p, @p_x_imp_q) eliminate ∃p through a fresh eigenparameter x
assume(P)                        {P} ⊢ P
deduct(@d, H)                    from Γ ∪ {H} ⊢ Q, derive Γ ⊢ H → Q
close(d)                         accept Γ ⊢ P as closed only when Γ = ∅
```

and these axiom schemas:

| group | axioms |
|-------|--------|
| falsity | `ax_false_elim` |
| equality | `ax_eq_refl`, `ax_eq_sym`, `ax_eq_trans` |
| equivalence | `ax_iff_left`, `ax_iff_right`, `ax_iff_intro` |
| combinators | `ax_I`, `ax_K`, `ax_B`, `ax_C`, `ax_S`, `ax_Phi` |
| arithmetic | `ax_natp_0`, `ax_natp_succ`, `ax_natp_plus`, `ax_plus_0`, `ax_plus_succ`, `ax_nat_ind`, `ax_natp_succ_inv`, `ax_natp_plus_inv` |
| successor separation | `ax_succ_ne_zero`, `ax_succ_injective` |
| order | `ax_le_refl`, `ax_le_zero`, `ax_le_succ`, `ax_le_trans`, `ax_le_antisym`, `ax_le_succ_congr`, `ax_le_succ_reflect`, `ax_lt_le_succ`, `ax_le_succ_lt`, `ax_not_lt_zero`, `ax_le_plus`, `ax_le_plus_cancel`, `ax_le_plus_left`, `ax_le_plus_cancel_left` |
| subtraction | `ax_sub_0`, `ax_sub_zero`, `ax_sub_succ`, `ax_natp_sub` |
| multiplication | `ax_mul_0`, `ax_mul_succ`, `ax_natp_mul` |
| classical (opt-in) | `ax_lem` — `p ∨ ¬p`, only in files declaring `classical` |
| disjunction | `ax_or_intro_left`, `ax_or_intro_right`, `ax_or_elim` |
| weakening | `ax_imp_1` |
| quantifiers | `ax_forall_inst`, `ax_ex_intro` |

A derivation value (`Thm`) has private fields, no public constructor and carries
a kernel id plus an interned hypothesis-set index.  The kernel crate forbids
`unsafe`.  Every proposition stored in a `Thm` has passed the sort gate in
[`sort.rs`](crates/zeta-core/src/sort.rs).  It is therefore impossible to write
`⊢ anything` from safe code outside the kernel; every closed theorem is either
an axiom instance or produced by the rules above from previously checked
derivations, and only `close` accepts an empty hypothesis set.  See
[docs/trust.md](docs/trust.md) for the full trust model and a rule-by-rule
soundness argument.

Untrusted derived macros expand to these primitive calls:

```text
instantiate_mp(@∀p, p, x)            ax_forall_inst; mp
unfold_phi(@thm, f, g, h, x)         ax_Phi; rewrite
unfold_i(@thm, x)                    ax_I; rewrite
exfalso(@false, P)                   ax_false_elim; mp
deduct_mp(@premise, @implication, H) mp; deduct
rewrite_then_mp(@eq, @premise, @imp) rewrite; mp
nat_ind(p, @base, @step)             ax_nat_ind; mp; mp
iff_intro(@p_imp_q, @q_imp_p)        ax_iff_intro; mp; mp
weaken(@thm, P)                      ax_imp_1(Q, P); mp
unfold_pred(@thm, p, x)              normalize p x; rewrite
fold_pred(@thm, p, x)                normalize p x; ax_eq_sym; mp; rewrite
inst(@∀p, x)                         ax_forall_inst; mp; normalize p x
generalize(x, @thm)                  p = [x]thm; p x = thm; forall_intro
generalize_as(p, x, @p_x)            fold_pred(@p_x, p, x); forall_intro(p, x)
normalize(@thm)                      one ax_* / congr + rewrite_at per redex
```

`unfold_pred` and `fold_pred` are proof-producing normalizers.  They reduce a
combinator prefix even when the flat spine carries extra arguments: from
`I f = f` they derive `I f x = f x` with `congr`, and likewise for `K/B/C/Φ`.
Every generated step is checked by the kernel, so a still-reducible term can
never be silently reported as a normal form.

`inst` reads the predicate off a `∀` theorem, so callers never repeat it.
`generalize(x, @thm)` infers `p = [x]thm`, folds the theorem into `p x` and
applies `forall_intro`. When inference is too large or the intended predicate
should be explicit, use `generalize_as(p, x, @p_x)`; it folds that exact instance
and applies the same kernel rule. `normalize` contracts every combinator redex
in one call.

`rewrite` is a **substitution** primitive, not a reduction engine: it takes a
proved equation `a = b` and replaces one syntactic occurrence of `a` in a proved
proposition by `b`.  There is no definitional equality, no normalisation and no
unification-based search.  The only traversals are the deterministic root-first
left-to-right walk used by `rewrite` and the explicit argument path used by
`rewrite_at`.

---

## Proof script format

```text
script      := (line)*
line        := 'theory' ('pa'|'zf'|'zfc')      -- optional header, default pa
             | 'classical'                      -- optional header; redundant (default) in zf/zfc
             | 'term' IDENT '=' term
             | 'import' IDENT '=' STRING ['(' IDENT ':=' term
                                         (',' IDENT ':=' term)* ')']
             | 'check' term
             | IDENT '=' call
             | '#' comment
             | <blank>

call        := 'mp' '(' '@' NAME ',' '@' NAME ')'
             | 'congr' '(' '@' NAME ',' term ')'
             | 'rewrite' '(' '@' NAME ',' '@' NAME ')'
             | 'rewrite_at' '(' '@' NAME ',' '@' NAME ',' path ')'
             | 'forall_intro' '(' term ',' term ',' '@' NAME ')'
             | 'assume' '(' term ')'
             | 'deduct' '(' '@' NAME ',' term ')'
             | macro
             | AXIOM [ '(' [term (',' term)*] ')' ]

macro       := 'instantiate_mp' '(' '@' NAME ',' term ',' term ')'
             | 'unfold_phi' '(' '@' NAME ',' term ',' term ',' term ',' term ')'
             | 'unfold_i' '(' '@' NAME ',' term ')'
             | 'exfalso' '(' '@' NAME ',' term ')'
             | 'deduct_mp' '(' '@' NAME ',' '@' NAME ',' term ')'
             | 'rewrite_then_mp' '(' '@' NAME ',' '@' NAME ',' '@' NAME ')'
             | 'nat_ind' '(' term ',' '@' NAME ',' '@' NAME ')'
             | 'unfold_pred' '(' '@' NAME ',' term ',' term ')'
             | 'fold_pred' '(' '@' NAME ',' term ',' term ')'
             | 'exists_intro' '(' term ',' term ',' '@' NAME ')'
             | 'assume_exists' '(' '@' NAME ',' term ')'
             | 'unfold_exists' '(' '@' NAME ',' '@' NAME ',' term ')'
             | 'deduct_hyp' '(' '@' NAME ',' '@' NAME ')'
             | 'ex_elim_infer' '(' term ',' term ',' '@' NAME ',' '@' NAME ')'
             | 'inst' '(' '@' NAME ',' term ')'
             | 'generalize' '(' term ',' '@' NAME ')'
             | 'generalize_as' '(' term ',' term ',' '@' NAME ')'
             | 'normalize' '(' '@' NAME ')'

term        := ATOM
             | '$' NAME
             | '(' term+ ')'
             | ('λ' | '\\') IDENT '.' term
NAME        := IDENT ('::' IDENT)*
path        := '(' INT* ')'
STRING      := '"' [^"]* '"'
```

* `(t1 ... tn)` applies the last element to the preceding ones.
* `$name` refers to a `term` definition; `@name` refers to a proof step. A term
  reference inserts its already elaborated term: it does not rebind free
  parameters under a later `λ`. Put bound-variable-dependent applications inside
  the lambda body or abstract those parameters in the helper definition.
* `NAME` may be qualified: `@lib::lemma` and `$lib::P` address items exported by
  `import lib = "..."`.  The `param@lib` spelling in display output is a private
  atom and is not accepted in source; write `$lib::param` instead.
* `λx. body` is bracket-abstracted to `I/K/B/C/S/Φ` in PA and to `I/K/B/C/S` in
  ZF/ZFC (no `Φ`); the body is written in the same RPN syntax, e.g.
  `λn. ((0 n +) n =)` is `λn. 0 + n = n`.
* `unfold_pred(@thm, p, x)` replaces `p x` by its combinator normal form;
  `fold_pred(@thm, p, x)` folds it back; `normalize(@thm)` contracts every
  redex at once.
* `exists_intro(p, x, @p_x)` folds `p x`, applies `ax_ex_intro`, then MP;
  include `natp(x)` in a natural-number witness predicate. `assume_exists(@e, x)`
  assumes the exact predicate instance read from `@e`; `unfold_exists(@p_x, @e, x)`
  unfolds that same instance; `ex_elim_infer(x, q, @e, @body)` eliminates using it.
  `deduct_hyp(@proof, @hyp_step)` discharges the exact proposition from an
  `assume` step. The kernel still enforces exact premises and eigenparameter
  freshness.
* `inst(@∀p, x)` instantiates a universal theorem with the predicate read off
  the theorem; `generalize(x, @thm)` infers the predicate by bracket abstraction
  and folds the theorem; `generalize_as(p, x, @p_x)` uses an explicit family when
  inference is too large or the intended predicate should be visible.
* Paths are argument indices; `()` selects the proposition itself.
* Comments start with `#`.
* Names are ASCII identifiers.  Atoms are any non-delimiter token, including
  Unicode (`→`, `∀`, `Φ`).
* Execution is sequential and fail-stop.  Errors report the source line, step
  name and the kernel's expected/found terms.
* `check <term>` is optional; when present it asserts that the last step's
  conclusion is that well-sorted proposition. If RPN differs, structurally
  matching formulas are compared recursively; corresponding `∀`/`∃` predicates
  open at the same fresh parameter, and locally mismatched subterms may use
  combinator normal forms. Both sides must retain exactly the same free-parameter
  identities, so a pre-elaborated `$term` is never captured by a check lambda.
* Macros expand transparently to primitive steps named `name#1`, `name#2`, …;
  `@name` refers to the last one.
* `assume(P)` opens a derivation with hypothesis `P`; `deduct(@d, H)` discharges
  exactly that hypothesis.  The final derivation must be closed (`Γ = ∅`), or
  execution fails with an "undischarged hypotheses" error.
* The JSON trace includes each step's `hypotheses` array (canonical RPN terms);
  `--verbose` prints `[open: …]` next to conditional steps.

Canonical RPN is the authoritative wire format.  The infix display
(`((0 + 0) = 0)`, `∀n. (natp(n) → ((0 + n) = n))`) interprets the combinator
equations for readability only and never feeds back into the checker.

---

## AI-facing interface

ZetaProver is designed around a finite action space and immediate local feedback:

* **Finite vocabulary.** `zetaprover rules` prints every rule, its arity, the
  sort discipline, every macro and its primitive expansion.
* **No hidden state.** A step is accepted or rejected solely on its arguments and
  the earlier steps.  There is no tactic state, no instance search and no
  backtracking.
* **Local errors.** The checker stops at the first bad step and reports the line,
  step, and the mismatching terms in canonical RPN (or the sort error).
* **Partial progress.** A failed run still reports how many steps were checked
  successfully (`checked_steps` in JSON), which is usable as partial credit.
* **Deterministic.** The same script always produces the same theorem; parsing
  and display are separate from checking.
* **Trace as training data.** `--json` emits every step with its rule, line and
  resulting proposition (RPN and pretty), plus the conclusion:

```json
{
  "ok": true,
  "file": "examples/universal_identity.zp",
  "step_count": 8,
  "steps": [
    {"index": 1, "name": "refl", "rule": "ax_eq_refl", "line": 25,
     "prop": "((x natp) (x natp) =)",
     "pretty": "(natp(x) = natp(x))", "hypotheses": []}
  ],
  "conclusion": {"prop": "((→ natp natp Φ) ∀)", "pretty": "∀n. (natp(n) → natp(n))"}
}
```

* **GVN-friendly.** Hash-consing shares every repeated subterm, and a theorem's
  value is just `(proposition, hypotheses)` — both interned, so the proof DAG is
  value-numbered for free.  `--gvn` reuses an already-checked derivation for a
  repeated value. `zetaprover batch` shares interned terms and parsed imports
  but checks each root in a fresh sort frame. See
  [docs/gvn.md](docs/gvn.md).

---

## Milestones and acceptance

| goal | how it is met |
|------|---------------|
| M0 baseline | `cargo test` and both original CLI examples pass; `Thm` is opaque; execution is fail-stop; JSON reports canonical RPN. |
| M1 universal identity | [`examples/universal_identity.zp`](examples/universal_identity.zp) checks `((→ natp natp Φ) ∀)` in 8 flat steps. |
| M2 right identity of addition | [`examples/plus_zero_universal.zp`](examples/plus_zero_universal.zp) checks `((→ natp (= (+ 0 C) I Φ) Φ) ∀)` in 21 expanded steps, with the nonzero instance `succ 0 + 0 = succ 0` still checked. |
| M3 left identity of addition | [`examples/zero_plus_universal.zp`](examples/zero_plus_universal.zp) checks `((→ natp (= (0 +) I Φ) Φ) ∀)` in 52 expanded steps via `ax_nat_ind`, `ax_plus_succ` and `assume`/`deduct`.  The trusted-kernel reference is [`tests/induction.rs`](crates/zeta-core/tests/induction.rs). |
| tooling: λ + bracket abstraction | [`examples/zero_plus_universal_short.zp`](examples/zero_plus_universal_short.zp) writes the same predicates with `λn. ...`, uses `unfold_pred` / `fold_pred`, and checks the same theorem in 18 source / 47 primitive steps. |
| A. signature validation | [`sort.rs`](crates/zeta-core/src/sort.rs) gates every theorem-producing rule; tests reject `natp (natp 0)` and `succ (natp 0)`. |
| B. Hilbert deduction | [docs/design.md](docs/design.md) §6: explicit per-node hypothesis sets, `assume` / `deduct` / `close`; no mutable context. |
| C. derived rules | `instantiate_mp`, `unfold_phi`, `unfold_i`, `exfalso`, `deduct_mp`, `rewrite_then_mp`, `nat_ind`, `unfold_pred`, `fold_pred`, `inst`, `generalize`, `generalize_as`, `normalize` in [`macros.rs`](crates/zeta-syntax/src/macros.rs), tested against primitive expansions or the same final theorem. |

---

## Design decisions and deviations from `SPEC.md`

1. **N-ary application nodes instead of Erlang cons cells.**  ZetaProver keeps
   the intended RPN order (`(a b +)` = `a + b`) and stores applications as
   `App(atom, [arg1, ..., argn])`.  Currying is represented by extending the
   argument spine.
2. **An explicit `rewrite` primitive.**  Explicit equational rewriting at a known
   occurrence is the Leibniz substitution principle, but avoids bookkeeping
   steps per redex.
3. **`=` is term equality.**  `ax_iff_left`/`ax_iff_right` are the two
   elimination directions for propositions viewed as boolean terms, and
   `ax_iff_intro` adds the introduction direction (propositional
   extensionality), completing the equivalence.  `↔` is surface sugar for `=`.
4. **`ax_nat_ind` is a predicate schema.**  It takes the predicate `p` as a
   parameter and builds the instance directly, rather than requiring the
   point-free encoding of `∀P` over predicates.
5. **Sort checking instead of tags.**  The kernel enforces the signature
   environment above without adding type tags to the AST.  Parameters keep one
   persistent sort per kernel.
6. **Generalization over parameters, not constants.**  `forall_intro` rejects
   reserved constants so `natp 0` cannot be generalized into `∀n. natp n`.
7. **No `$d`, no `$f`, no binder in the kernel.**  The surface `λx. body` is
   compiled away by bracket abstraction; the kernel still has no
   capture-avoiding substitution, no capture and no α-equivalence.
8. **Bracket abstraction is untrusted.**  It builds `I/K/B/C/S/Φ` terms before the
   kernel sees them; the kernel only checks the resulting propositions.
9. **Explicit hypothesis sets, not a context.**  `assume`/`deduct` attach an
   immutable set `Γ` to each derivation node; there is no mutable goal stack or
   tactic state.  The final step must be closed.
10. **Sequential steps.** Each proof is checked in order. Independent root scripts
    can be replayed in parallel with `tools/replay_all.py -j N`.

---

## Status against the spec's phases

* **Phase 1 — Minimal kernel: done (Rust).**
  Opaque theorems, combinators `I K B C S Φ`, `mp`, equality reasoning, Peano
  fragment, universal generalization, Hilbert deduction and a checked example
  suite covering M0-M3, falsity, successor separation and lemma imports.
* **Phase 2 — Soundness: substantially done.**
  Opaque `Thm`, private constructors, kernel/arena id checks, no `unsafe`, a
  sort gate at the kernel boundary, documented trust assumptions.
* **Phase 3 — Usability: partial.**
  Canonical RPN parser/printer, a readable display layer, universal
  generalization, Hilbert deduction, derived-rule macros, λ/bracket
  abstraction with `S`, point-free helpers (`inst` / `generalize` /
  `normalize`) and a 123-module arithmetic library exist.
* **Phase 4 — AI integration: partial.**
  Deterministic flat traces, step-level checking, JSON traces, a printed rule
  vocabulary and localized errors exist.  RL rewards, beam search and model
  integration are future work.
* **Phase 5 — Mathematics: core arithmetic done.**
  PA-Core 1.0 ships a checked core arithmetic library: order, addition,
  multiplication, subtraction, induction schemas and a classical layer.
  Later milestones added PA-NumberTheory B1, ZFC Z0–Z5 and the ZF math
  libraries M0–M4 (foundation, set algebra, functions, order and quotients).

### Checked addition associativity

`examples/plus_assoc_universal.zp` proves
`∀a. natp(a) → ∀b. natp(b) → ∀c. natp(c) → (a+b)+c = a+(b+c)`.
The 161-step primitive trace replays the base and successor proofs, performs
`nat_ind` on `c`, then generalizes `b` and `a`. No new kernel axiom or rule is
introduced. `examples/plus_assoc_induct_c.zp` is the 111-step induction wrapper.
`examples/plus_assoc_instantiated.zp` imports the universal theorem and specializes
it at `a = 0+0`, `b = 0`, `c = 0` in 221 primitive steps.

`deduct2(@thm, H1, H2)` discharges H1 first, then H2, producing
`H2 → (H1 → conclusion)` with two primitive `deduct` calls.

### Existential quantifier, equivalence and order

`∃ : (D → Prop) → Prop` is a built-in constant, dual to `∀` (`D = Nat` in PA,
`Set` in ZF/ZFC).
`ax_ex_intro(p, x)` proves `p x → ∃p`; the elimination rule

```text
ex_elim(p, x, q, @∃p, @(p x → q))  ⟹  q
```

is a primitive inference rule with the same eigenparameter discipline as
`forall_intro`: `x` must not occur in `p`, in `q`, or in an open hypothesis.
`examples/exists_elim.zp` proves `(∃n. n = 0) → (∃n. 0 = n)` through exactly
this pattern.

`ax_iff_intro(p, q) : (p → q) → (q → p) → (p = q)` is propositional
extensionality.  With the existing `ax_iff_left` / `ax_iff_right` it makes `=`
on propositions a complete equivalence; `iff_intro(@p→q, @q→p)` is a macro over
the axiom and two `mp` steps.

`≤` and `<` are primitive `Nat → Nat → Prop` relations.  The axiom set gives
reflexivity, `0 ≤ x`, `x ≤ succ x`, transitivity, antisymmetry, successor
congruence and reflection, the two strict/weak bridges
`x < y ↔ succ x ≤ y`, and `¬(x < 0)`.  `examples/order_basics.zp` derives
`x < succ x`.

`≥` and `>` are **zero-cost surface sugar**: `(a b ≥)` elaborates directly to
the primitive `(b a ≤)`, and `(a b >)` to `(b a <)`.  `↔` elaborates to `=`.
None of these has a kernel constant or an axiom.  `examples/order_sugar.zp`
checks `1 ≥ 0` as the primitive `0 ≤ 1`.

### Truncated subtraction and disjunction

`- : Nat → Nat → Nat` is truncated subtraction, defined by the three recursion
equations `a - 0 = a`, `0 - b = 0`, `succ a - succ b = a - b` plus
`natp (a - b)` closure.  Checked library lemmas:

- `succ a + b = succ (a + b)` (`left_succ_plus.zp`);
- `a ≤ a + k` (`le_self_plus.zp`);
- `b ≤ a → b + (a - b) = a` (`sub_add.zp`, 562 steps);
- `a ≤ b = ∃k. a + k = b` (`le_exists_add.zp`, using `sub_add` and `ex_elim`);
- `a + k = b → a ≤ b` (`plus_eq_le.zp`, a corollary of the characterization);
- `a - a = 0` (`sub_self.zp`).

`∨ : Prop → Prop → Prop` has the standard introduction/elimination schemas.
`nat_cases.zp` proves `b = 0 ∨ ∃k. b = succ k`, the case split used by the
subtraction proofs.  `ax_imp_1` / `weaken` supply the vacuous implication that
the primitive `deduct` rule cannot add.  `congr_fun(@a_eq_b, f)` lifts an
equation under a fixed function.

The library derives the full truncated-subtraction interface: `a - b = 0 ↔ a ≤ b`,
`0 < a - b ↔ b < a`, `(a - b) - c = a - (b + c)`, `(a + c) - (b + c) = a - b`,
`a - b ≤ c ↔ a ≤ b + c`, both monotonicity directions and the four
`b ≤ a` recovery laws (`library/nat/sub/`).

### Multiplication

`* : Nat → Nat → Nat` is primitive multiplication, defined by the two Peano
recursion equations on its second argument:

```text
ax_mul_0(x)     : x * 0 = 0
ax_mul_succ(x, y) : natp x → natp y → x * succ y = x + x * y
ax_natp_mul(x, y) : natp x → natp y → natp (x * y)
```

The zero equation is unguarded, so `t * 0` can be rewritten away before `natp t`
is known; the successor equation is guarded like `ax_plus_succ`, and its
right-hand side stays inside Nat through `ax_natp_plus`, which is what makes an
induction on the second factor work.  Checked instances:

- `natp a → a * 1 = a` ([mul_one.zp](examples/mul_one.zp), 36 steps);
- `natp a → a * 2 = a + a` ([mul_two.zp](examples/mul_two.zp), 77 steps),
  which imports the previous lemma with `(a := a)` and rewrites it into
  `ax_mul_succ` — the library import replaces a copy-pasted specialization;
- `natp a → 0 * a = 0` ([zero_mul.zp](examples/zero_mul.zp), 76 steps) by
  induction on `a`.

`*` is rendered infix by display like `+` and `-`, and rejected for non-Nat
arguments by the same sort gate.  The library derives the commutative semiring
(`mul_comm`, `mul_assoc`, both distributive laws), order monotonicity and
reflection under positive factors, nonzero cancellation, the zero-product and
unit-factor criteria, and multiplication over truncated subtraction
(`library/nat/mul/`).

### Classical opt-in

Classical reasoning is not part of the default.  The kernel gains exactly one
classical axiom, and a script must opt in before using it:

```text
ax_lem(p) : p ∨ ¬p
```

```text
classical

lem = ax_lem(p)
```

`classical` must be the first statement of the file.  Without it, calling
`ax_lem` is an execution error, and importing a proof whose derivation used a
classical axiom is also an error:

```text
error: line 1: step `import dne`: imported proof `classical_dne.zp` depends on
classical axioms; add `classical` at the top of this file to import it
```

The gate is on **use**, not on the declaration: a file that declares `classical`
but proves its theorem constructively stays importable from constructive files,
and classicality propagates transitively through imports and through the
per-run cache.

DNE is not a second axiom - it is derived from `ax_lem` with `ax_or_elim` in
[classical_dne.zp](examples/classical_dne.zp) (14 steps,
`¬¬p → p`), and [classical_use.zp](examples/classical_use.zp) imports it at a
concrete proposition with `(p := (0 0 =))`.  Since every classical step is an
explicit `ax_lem` in the trace, `grep ax_lem examples/*.zp` is the analogue of
Lean's `#print axioms`: it tells you exactly which checked theorems are
classical.  The executor policy lives in untrusted code; the kernel only
sort-checks the axiom, so a careless driver could still call it knowingly.

### Current expressive limits

The v0.16.0 core instantiates quantified axioms, chains them with `mp`,
rewrites with proved equations, sort-checks every step, generalizes over an
admissible parameter, eliminates existentials through a fresh parameter,
discharges explicit hypotheses, runs induction proofs (including strong,
double and interval induction), elaborates `λx. body` into point-free
combinators, and imports checked library modules with namespaced exports,
private parameters and import-time substitution.  The limits are:

* **classical reasoning is opt-in** — `¬P` is `P → False`; classical steps need
  a `classical` declaration, are visible as `ax_lem` in the trace, and imports
  of a classical proof are rejected by constructive files;
* **quantifiers range over one theory-fixed domain** — Nat in PA, Set in
  ZF/ZFC; there is no higher-order or many-sorted quantification within one
  kernel; a predicate reaches a library module as an import parameter, not as a
  quantified value; Z5 ZF/ZFC have complete axiom lists (choice only in ZFC),
  the ordered-pair/Cantor/choice library and an independent set catalog/index,
  but no metatheoretic independence proof or PA interpretation on omega;
* **normalization is beta-only** — saturated `I/K/B/C/S/Φ` prefixes reduce with
  proof-producing witnesses; there is no η or function extensionality;
* **imports replay per process** — the cache is per run; a cross-run cache
  would need a proof-certificate format with its own checker;
* **checking within a proof is sequential** and uncompressed — the dependency DAG is recorded
  and value-numbered (GVN, opt-in), but not parallelized or factored into
  lemmas;
* **GVN is per script.**  Its value tables are cleared at script boundaries
  because elaboration (η-reduction) depends on the sort state; across scripts
  only arena terms and parsed imports are shared. Nothing is cached across processes.

---

## Repository layout

```text
crates/zeta-core/      trusted kernel (term arena, sort gate, Thm, rules, axioms)
crates/zeta-syntax/    untrusted parsing, display, bracket abstraction, macros, executor
  src/bracket.rs       λx. body  →  I/K/B/C/S/Φ
crates/zeta-cli/       untrusted `zetaprover` binary
library/               PA-Core 1.0: Peano arithmetic modules (logic, nat/*)
library/set/           ZFC Z1–Z4 set-theory library + generated catalog.json (outside PA scopes)
docs/set-library.md    generated ZFC set-library theorem index (do not hand-edit)
library/math/          independent ZF scopes: set (M2), function (M3), order (M4)
examples/math/         independent clients for those scopes
docs/math-set.md       generated M2 index (do not hand-edit)
docs/math-function.md  generated M3 index (do not hand-edit)
docs/math-order.md     generated M4 index (do not hand-edit)
library/catalog.json   machine-readable public interface of the library
examples/              checked proof scripts (M0-M4, tooling, library imports)
examples/library/      client proofs that import library modules
examples/set/          ZFC Z0–Z4 set-domain clients (including imported library uses)
tools/                 catalog builder/verifier and full-corpus replay
docs/trust.md          trust model, soundness argument, limitations
docs/design.md         parameters, generalization, deduction, induction
docs/pa-core.md        PA-Core 1.0 coverage of A0-A8
docs/pa-library.md     generated theorem index
docs/pa-library-plan.md roadmap for the number-theory release
SPEC.md                the design spec
GOAL.md                milestones and acceptance criteria
AGENTS.md              repository conventions for AI agents
notes.md               design notes
```

---

## Roadmap

Near term:

1. PA-NumberTheory 1.0: divisibility, parity, congruence, division with
   remainder, gcd/lcm, primes and finite encodings, as planned in
   [docs/pa-library-plan.md](docs/pa-library-plan.md).  Each stage defines
   relations as formulas with `natp` witnesses instead of adding function
   symbols or arithmetic axioms.
2. Proof compression by factoring repeated sub-derivations into lemmas —
   value numbering and its report (`--gvn --gvn-report`) landed in v0.17.0; the
   factoring itself is open.
3. Parallel step checking over the dependency DAG.
4. A stable JSON schema for training-data generation, including the
   `hypotheses` field introduced in v0.3.0 and the `proof_dag` block.

Longer term: full first-order logic, full ZF/ZFC set axioms and a type-theory
foundation, and import/export bridges.  The ZFC handoff route has completed Z0
(theory-scoped Set domain/membership), Z1 (extensionality, empty set, pairing),
Z2 (mode-checked separation/replacement), Z3 (union, power set, infinity,
foundation and omega), Z4 (choice and the ZF/ZFC split) and Z5 (independent set
catalog, generated theorem index and release evidence).  Later extension work
(omega arithmetic/PA interpretation) remains outside this route.  The prover is intentionally not Gentzen-style: there is
no context, no goal, no tactic language and no elaborator to fight.
