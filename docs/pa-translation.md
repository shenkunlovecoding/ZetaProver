# Standard PA translation into PA-Core (ZP)

This document specifies how the first-order Peano fragment is represented in
ZetaProver.  It is the translation contract for PA-Core 1.0: how PA formulas and
proofs map to ZP terms, guards and induction schemas.

## Sorts and relative quantifiers

PA individual variables are translated to ZP `Nat`-sorted terms. A variable's
`Nat` sort is enforced by the trusted sort gate; it is not the same thing as a
proof of the predicate `natp(x)`. Public arithmetic theorems therefore retain
explicit guards:

```text
∀ᴺx. P(x)  :=  ∀x. natp(x) → P(x)
∃ᴺx. P(x)  :=  ∃x. natp(x) ∧ P(x)
```

The implementation has only Nat-only `∀`/`∃`; `∀ᴺ` and `∃ᴺ` are contract
notation, not additional kernel binders. The `∧` in `∃ᴺ` is the constructive
primitive conjunction selected for PA-Core (`ax_and_intro`, `ax_and_left`, and
`ax_and_right`). No higher-order quantification is introduced: a predicate
parameter in a library file is a module/schema parameter elaborated by import
substitution, not a quantified function variable.

## Peano symbols and axioms

The standard PA symbols map as follows:

| PA | ZP term / schema | Translation condition |
|---|---|---|
| zero `0` | `0` | `Nat` sort; `ax_natp_0` supplies `natp 0` |
| successor `S(x)` | `(x succ)` | `ax_natp_succ` supplies `natp x → natp(Sx)` |
| addition `x+y` | `(x y +)` | `ax_plus_0`, `ax_plus_succ`, `ax_natp_plus` |
| multiplication `x·y` | `(x y *)` | `ax_mul_0`, `ax_mul_succ`, `ax_natp_mul` |
| equality | `(x y =)` | polymorphic equality, restricted to same sort by the sort gate |
| induction | `nat_ind(P, @base, @step)` | primitive trace expands the induction schema |

The recursive equations are oriented on the second argument:

```text
x + 0 = x
x + S(y) = S(x + y)
x · 0 = 0
x · S(y) = x + (x · y)
```

The addition and multiplication equations are guarded according to their
kernel schemas. For example, `ax_plus_succ(x,y)` has the naturality premises
needed to keep both sides in `Nat`; an exported theorem must discharge these
premises or expose them explicitly in its public proposition. `ax_mul_0(x)` is
the unguarded zero equation, while multiplication closure and successor
recursion carry the relevant `natp` conditions.

## Induction schema mapping

For a PA formula `P(n)` with any number of free arithmetic parameters, the
translation is the guarded schema:

```text
base       : P(0)
step       : ∀n. natp(n) → (P(n) → P(S(n)))
conclusion : ∀n. natp(n) → P(n)
```

In source scripts the trusted kernel-facing form is:

```text
nat_ind($P, @base, @step)
```

`$P` is a source-level predicate expression compiled to the existing
combinator representation. `nat_ind` is an untrusted convenience elaborator;
its trace contains the primitive induction schema application and does not
create a tactic state or a hidden context. The induction eigenparameter must
not remain in an open hypothesis, and the final public theorem must be closed.

A schema parameter such as `P` is not a new ZP function symbol and does not
assert existence of a function. It is replaced at import time with a concrete
predicate expression. This is the boundary that prevents the translation from
silently adding higher-order quantification.

## Logical and order side conditions

PA formulas using conjunction, disjunction, implication and negation are
translated to the corresponding ZP proposition terms. Negation is defined as
`P → False`; constructive and classical quantifier-negation results remain
separate. In particular:

```text
¬∃ᴺx.P(x) ↔ ∀ᴺx.¬P(x)
```

is a constructive target, while the converse transformation involving
`¬∀ᴺ` and `∃ᴺ¬` belongs to the opt-in classical layer unless independently
proved constructively.

The library's `≤`, `<`, and truncated subtraction are ZP arithmetic interfaces,
not extra PA primitive symbols.

## 范围

PA-Core 1.0 交付的是翻译后的定理库：每条导出都有精确的闭命题、可重放的
primitive trace、递归依赖摘要和精确的公理足迹（见 `library/catalog.json`）。
ZP 与 PA 的等价性、保守性或等一致性是独立的元理论任务，不在库的交付范围内。
ZP 的算术公理也不是“PA 的唯一呈现方式”这一主张。
