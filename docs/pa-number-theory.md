# PA-NumberTheory 1.0 theorem index

Generated from [`library/nat/number_theory/catalog.json`](../library/nat/number_theory/catalog.json) by
`tools/build_pa_catalog.py`; do not edit by hand.  Each row is a closed
theorem the kernel replayed, stated in readable display form.  `steps`
is the length of the primitive replay of its source module; `*` marks a
theorem whose axiom footprint includes the classical `ax_lem`.

PA-NumberTheory 1.0 is in progress; this index currently lists the checked subset of B0-B5.

(31 exports over 4 library directories.)

## library/nat/number_theory/congruence

| theorem id | statement | steps |
|---|---|---|
| `nat.number_theory.congruence.congruence_add` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ∀i. (natp(i) → ∀j. (natp(j) → (∃k. (natp(k) ∧ ∃i. (natp(i) ∧ ((n + (j * k)) = (m + (j * i))))) → (∃n. (natp(n) ∧ ∃m. (natp(m) ∧ ((k + (j * n)) = (i + (j * m))))) → ∃n0. (natp(n0) ∧ ∃n1. (natp(n1) ∧ (((n + k) + (j * n0)) = ((m + i) + (j * n1)))))))))))) | 3803 |
| `nat.number_theory.congruence.congruence_mod_zero` | ∀n. (natp(n) → ∀m. (natp(m) → (∃k. (natp(k) ∧ ∃i. (natp(i) ∧ ((n + (0 * k)) = (m + (0 * i))))) = (n = m)))) | 286 |
| `nat.number_theory.congruence.congruence_mul` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ∀i. (natp(i) → ∀j. (natp(j) → (∃k. (natp(k) ∧ ∃i. (natp(i) ∧ ((n + (j * k)) = (m + (j * i))))) → (∃n. (natp(n) ∧ ∃m. (natp(m) ∧ ((k + (j * n)) = (i + (j * m))))) → ∃n0. (natp(n0) ∧ ∃n1. (natp(n1) ∧ (((n * k) + (j * n0)) = ((m * i) + (j * n1)))))))))))) | 9925 |
| `nat.number_theory.congruence.congruence_refl` | ∀n. (natp(n) → ∀m. (natp(m) → ∃k. (natp(k) ∧ ∃i. (natp(i) ∧ ((m + (n * k)) = (m + (n * i))))))) | 163 |
| `nat.number_theory.congruence.congruence_sym` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → (∃i. (natp(i) ∧ ∃j. (natp(j) ∧ ((m + (n * i)) = (k + (n * j))))) → ∃i. (natp(i) ∧ ∃j. (natp(j) ∧ ((k + (n * i)) = (m + (n * j))))))))) | 253 |
| `nat.number_theory.congruence.congruence_trans` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ∀i. (natp(i) → (∃k. (natp(k) ∧ ∃j. (natp(j) ∧ ((n + (i * k)) = (m + (i * j))))) → (∃n. (natp(n) ∧ ∃j. (natp(j) ∧ ((m + (i * n)) = (k + (i * j))))) → ∃m. (natp(m) ∧ ∃j. (natp(j) ∧ ((n + (i * m)) = (k + (i * j))))))))))) | 2110 |

## library/nat/number_theory/divisibility

| theorem id | statement | steps |
|---|---|---|
| `nat.number_theory.divisibility.divides_add` | ∀n. (natp(n) → ∀m. (∃k. (natp(k) ∧ (m = (n * k))) → ∀k. (∃m. (natp(m) ∧ (k = (n * m))) → ∃i. (natp(i) ∧ ((m + k) = (n * i)))))) | 1113 |
| `nat.number_theory.divisibility.divides_antisym` | ∀n. (natp(n) → ∀m. (natp(m) → (∃k. (natp(k) ∧ (m = (n * k))) → (∃k. (natp(k) ∧ (n = (m * k))) → (n = m))))) | 16134 |
| `nat.number_theory.divisibility.divides_boundaries` | ∀n. (natp(n) → ((∃m. (natp(m) ∧ (0 = (n * m))) ∧ (∃m. (natp(m) ∧ (n = (0 * m))) = (n = 0))) ∧ ∃m. (natp(m) ∧ (n = (succ(0) * m))))) | 2647 |
| `nat.number_theory.divisibility.divides_boundaries.divides_zero` | ∀n. ∃m. (natp(m) ∧ (0 = (n * m))) | 2647 |
| `nat.number_theory.divisibility.divides_boundaries.one_divides` | ∀n. (natp(n) → ∃m. (natp(m) ∧ (n = (succ(0) * m)))) | 2647 |
| `nat.number_theory.divisibility.divides_boundaries.zero_divides_iff` | ∀n. (natp(n) → (∃m. (natp(m) ∧ (n = (0 * m))) = (n = 0))) | 2647 |
| `nat.number_theory.divisibility.divides_mul` | ∀n. (natp(n) → ∀m. (∃k. (natp(k) ∧ (m = (n * k))) → ∀k. (natp(k) → ∃i. (natp(i) ∧ ((m * k) = (n * i)))))) | 1259 |
| `nat.number_theory.divisibility.divides_refl` | ∀n. (natp(n) → ∃m. (natp(m) ∧ (n = (n * m)))) | 104 |
| `nat.number_theory.divisibility.divides_sub` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ((k ≤ m) → (∃k. (natp(k) ∧ (m = (n * k))) → (∃m. (natp(m) ∧ (k = (n * m))) → ∃i. (natp(i) ∧ ((m - k) = (n * i))))))))) | 10850 |
| `nat.number_theory.divisibility.divides_sub.zero_divisor_boundary` | ∀n. (natp(n) → ∀m. (natp(m) → (∃m. (natp(m) ∧ (n = (0 * m))) → (∃n. (natp(n) ∧ (m = (0 * n))) → ∃k. (natp(k) ∧ ((n - m) = (0 * k))))))) | 10850 |
| `nat.number_theory.divisibility.divides_trans` | ∀n. (natp(n) → ∀m. (∃k. (natp(k) ∧ (m = (n * k))) → ∀k. (∃n. (natp(n) ∧ (k = (m * n))) → ∃m. (natp(m) ∧ (k = (n * m)))))) | 1263 |

## library/nat/number_theory/division

| theorem id | statement | steps |
|---|---|---|
| `nat.number_theory.division.divrem_exists` | ∀n. (natp(n) → ((0 < n) → ∀m. (natp(m) → ∃k. (natp(k) ∧ ∃i. (natp(i) ∧ ((m = ((n * k) + i)) ∧ (i < n))))))) | 1587 |
| `nat.number_theory.division.divrem_unique` | ∀n. (natp(n) → ∀m. (natp(m) → ((0 < m) → ∀k. (natp(k) → ∀i. (natp(i) → ∀j. (natp(j) → ∀n0. (natp(n0) → (((n = ((m * k) + i)) ∧ (i < m)) → (((n = ((m * j) + n0)) ∧ (n0 < m)) → ((k = j) ∧ (i = n0))))))))))) | 6765 |

## library/nat/number_theory/parity

| theorem id | statement | steps |
|---|---|---|
| `nat.number_theory.parity.add_even_even` | ∀n. (natp(n) → ∀m. (natp(m) → (∃m. (natp(m) ∧ (n = (m + m))) → (∃n. (natp(n) ∧ (m = (n + n))) → ∃k. (natp(k) ∧ ((n + m) = (k + k))))))) | 1138 |
| `nat.number_theory.parity.add_even_odd` | ∀n. (natp(n) → ∀m. (natp(m) → (∃m. (natp(m) ∧ (n = (m + m))) → (∃n. (natp(n) ∧ (m = succ((n + n)))) → ∃k. (natp(k) ∧ ((n + m) = succ((k + k)))))))) | 1505 |
| `nat.number_theory.parity.add_odd_even` | ∀n. (natp(n) → ∀m. (natp(m) → (∃m. (natp(m) ∧ (n = succ((m + m)))) → (∃n. (natp(n) ∧ (m = (n + n))) → ∃k. (natp(k) ∧ ((n + m) = succ((k + k)))))))) | 1956 |
| `nat.number_theory.parity.add_odd_odd` | ∀n. (natp(n) → ∀m. (natp(m) → (∃m. (natp(m) ∧ (n = succ((m + m)))) → (∃n. (natp(n) ∧ (m = succ((n + n)))) → ∃k. (natp(k) ∧ ((n + m) = (k + k))))))) | 1930 |
| `nat.number_theory.parity.classification` | ∀n. (natp(n) → (∃m. (natp(m) ∧ (n = (m + m))) ∨ ∃m. (natp(m) ∧ (n = succ((m + m)))))) | 425 |
| `nat.number_theory.parity.disjoint` | ∀n. (natp(n) → (∃m. (natp(m) ∧ (n = (m + m))) → ¬∃m. (natp(m) ∧ (n = succ((m + m)))))) | 1061 |
| `nat.number_theory.parity.even_succ_iff_odd` | ∀n. (natp(n) → (∃m. (natp(m) ∧ (succ(n) = (m + m))) = ∃m. (natp(m) ∧ (n = succ((m + m)))))) | 709 |
| `nat.number_theory.parity.mul_even_factor` | ∀n. (natp(n) → ∀m. (natp(m) → (∃m. (natp(m) ∧ (n = (m + m))) → ∃k. (natp(k) ∧ ((n * m) = (k + k)))))) | 3544 |
| `nat.number_theory.parity.mul_odd_even` | ∀n. (natp(n) → ∀m. (natp(m) → (∃m. (natp(m) ∧ (n = succ((m + m)))) → (∃n. (natp(n) ∧ (m = (n + n))) → ∃k. (natp(k) ∧ ((n * m) = (k + k))))))) | 5721 |
| `nat.number_theory.parity.mul_odd_odd` | ∀n. (natp(n) → ∀m. (natp(m) → (∃m. (natp(m) ∧ (n = succ((m + m)))) → (∃n. (natp(n) ∧ (m = succ((n + n)))) → ∃k. (natp(k) ∧ ((n * m) = succ((k + k)))))))) | 8259 |
| `nat.number_theory.parity.odd_to_even_succ` | ∀n. (natp(n) → (∃m. (natp(m) ∧ (n = succ((m + m)))) → ∃m. (natp(m) ∧ (succ(n) = (m + m))))) | 222 |
| `nat.number_theory.parity.successor_toggle` | ∀n. (natp(n) → (∃m. (natp(m) ∧ (n = (m + m))) = ∃m. (natp(m) ∧ (succ(n) = succ((m + m)))))) | 105 |
