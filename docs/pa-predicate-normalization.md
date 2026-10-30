# Predicate normalization at import

A schema can accept a predicate whose point-free representation contains
combinator redexes. An explicit **beta import** first proves a normal-form
equality and instantiates the imported schema with the checked right-hand side:

```zp
term Q = λx. (x (0 I) =)
import schema = "../../library/logic/not_exists_forall_not.zp" (P := beta($Q))

# The imported theorem uses Q_nf = (= 0 C), not Q itself.
# The import exports a closed proof Q = Q_nf as @schema::__beta_P.
sym = ax_eq_sym($Q, (= 0 C))
back = mp(@schema::__beta_P, @sym)
first = rewrite_at(@back, @schema, (0 0 0))
result = rewrite_at(@back, @first, (1 0 0 1))
check ((($Q ∃) False →) (((→ $Q B) False C) ∀) →)
```

Paths are zero-based argument indices in the actual RPN application tree.
Here the two `rewrite_at` calls transport the two predicate occurrences from
`Q_nf` back to `Q`. The result is checked by primitive kernel rules; importing
at `Q_nf` does **not** automatically transport the conclusion or other exported
steps. Ordinary `rewrite` only replaces the first occurrence, and a later
rewrite can even match inside a previously replaced term. Inspect the actual RPN
and choose paths for the particular schema. The example's `Q` is a real lambda:
its body contains the redex `I 0`, while its compiled normal form is `(= 0 C)`.

## 证据与缓存

`beta(...)` is special syntax only in an import parameter binding, not a
standalone term constructor. For `import NAME = ... (P := beta(Q))`:

- `Q` is elaborated in the caller's scope. The normalizer produces a closed
  kernel-checked equality `Q = Q_nf`; the executor reads its **right-hand side**
  as the substitution for `P`. Free parameters not substituted in the imported
  file retain their private import scope. As usual, bindings must name free
  parameters, not reserved constants.
- The equality is available as `@NAME::__beta_P`. Its primitive proof steps
  appear in the execution trace. If the imported file exports a theorem with
  that reserved evidence name, the import is rejected rather than overwriting
  it. Evidence names are determined separately for each bound parameter.
- The per-run cache keys the checked import by source and normalized bindings.
  Two original terms with the same normal form can reuse the imported proof,
  but each import still produces its own equality evidence and trace. This is
  in-memory reuse of checked theorems within one process.
- Proof DAG metadata records the actual primitive evidence dependencies and
  prefixes nested import names. An imported theorem's classical-use gate
  remains in force; beta normalization cannot make a classical proof available
  to a constructive script.

## Limits

This is proof-producing reduction of saturated `I`, `K`, `B`, `C`, `S`, and
`Φ` combinator redexes; underapplied combinators remain.  It is beta only: no
function extensionality or eta equality is inferred, so pointwise agreement is
not a proof of function equality.  A substituted term that normalizes may still
fail to replay if the schema's other side conditions do not hold.

The import uses a limit of 10,000 contractions, which caps the number of
reduction steps (not term size, memory or elapsed time).  A failed normalization
or later failed import is not sort-atomic: kernel calls made before the failure
may have already constrained sorts in the current kernel.

`crates/zeta-syntax/tests/beta_import.rs` covers the internal-redex lambda,
transport and exact RPN, separate evidence for cache reuse, private sort scopes,
name collisions, nested DAG parents, and the classical gate.
