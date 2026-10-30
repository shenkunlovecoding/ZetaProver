# PA-Core 1.0 theorem index

Generated from [`library/catalog.json`](../library/catalog.json) by
`tools/build_pa_catalog.py`; do not edit by hand.  Each row is a closed
theorem the kernel replayed, stated in readable display form.  `steps`
is the length of the primitive replay of its source module; `*` marks a
theorem whose axiom footprint includes the classical `ax_lem`.

(145 exports over 7 library directories.)

## library/logic

| theorem id | statement | steps |
|---|---|---|
| `logic.and_assoc` | (((p ∧ q) ∧ r) = (p ∧ (q ∧ r))) | 47 |
| `logic.and_comm` | ((p ∧ q) = (q ∧ p)) | 21 |
| `logic.and_idempotent` | ((p ∧ p) = p) | 12 |
| `logic.classical_contradiction` | (¬¬p → p) | 14 * |
| `logic.classical_contrapositive` | ((¬q → ¬p) → (p → q)) | 20 * |
| `logic.classical_guarded_not_forall_iff` | (¬∀n. (natp(n) → P(n)) = ∃n. (natp(n) ∧ ¬P(n))) | 91 * |
| `logic.classical_imp_or_iff` | ((p → q) = (¬p ∨ q)) | 34 * |
| `logic.classical_least_number` | (∃n. (natp(n) ∧ P(n)) → ∃n. (natp(n) ∧ (P(n) ∧ ∀m. (natp(m) → ((m < n) → ¬P(m)))))) | 2299 * |
| `logic.classical_not_and_iff_or_not` | (¬(p ∧ q) = (¬p ∨ ¬q)) | 60 * |
| `logic.contraposition` | ((p → q) → (¬q → ¬p)) | 20 |
| `logic.guarded_not_exists_iff` | (¬∃n. (natp(n) ∧ P(n)) = ∀n. (natp(n) → ¬P(n))) | 73 |
| `logic.imp_composition` | ((p → q) → ((q → r) → (p → r))) | 29 |
| `logic.imp_contraction` | ((p → (p → q)) → (p → q)) | 6 |
| `logic.imp_identity` | (p → p) | 2 |
| `logic.imp_permutation` | ((p → (q → r)) → (q → (p → r))) | 14 |
| `logic.not_exists_forall_not` | (¬∃n. P(n) → ∀n. ¬P(n)) | 17 |
| `logic.not_exists_iff_forall_not` | (¬∃n. P(n) = ∀n. ¬P(n)) | 35 |
| `logic.not_or_iff_and_not` | (¬(p ∨ q) = (¬p ∧ ¬q)) | 30 |
| `logic.or_assoc` | (((p ∨ q) ∨ r) = (p ∨ (q ∨ r))) | 57 |
| `logic.or_comm` | ((p ∨ q) = (q ∨ p)) | 31 |

## library/nat/add

| theorem id | statement | steps |
|---|---|---|
| `nat.add.left_succ_plus` | ∀n. (natp(n) → ∀m. (natp(m) → ((succ(n) + m) = succ((n + m))))) | 109 |
| `nat.add.plus_assoc_induct_c` | (natp(a) → (natp(b) → ∀n. (natp(n) → (((a + b) + n) = (a + (b + n)))))) | 111 |
| `nat.add.plus_assoc_succ` | ((((a + b) + c) = (a + (b + c))) → (natp(a) → (natp(b) → (natp(c) → (((a + b) + succ(c)) = (a + (b + succ(c)))))))) | 36 |
| `nat.add.plus_assoc_universal` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → (((n + m) + k) = (n + (m + k)))))) | 161 |
| `nat.add.plus_assoc_zero` | (natp(a) → (natp(b) → (((a + b) + 0) = (a + (b + 0))))) | 35 |
| `nat.add.plus_cancel` | ∀n. ∀m. ∀k. (((k + n) = (k + m)) → (n = m)) | 140 |
| `nat.add.plus_cancel.right_cancel` | ∀n. ∀m. ∀k. (((n + k) = (m + k)) → (n = m)) | 140 |
| `nat.add.plus_comm` | ∀n. (natp(n) → ∀m. (natp(m) → ((n + m) = (m + n)))) | 273 |
| `nat.add.plus_eq_right` | ∀n. (natp(n) → ∀m. (natp(m) → (((n + m) = m) = (n = 0)))) | 645 |
| `nat.add.plus_eq_self` | ∀n. (natp(n) → ∀m. (((n + m) = n) = (m = 0))) | 255 |
| `nat.add.plus_eq_zero` | ∀n. ∀m. ((n = 0) → ((m = 0) → ((n + m) = 0))) | 623 |
| `nat.add.plus_eq_zero.left_zero` | ∀n. (natp(n) → ∀m. (natp(m) → (((n + m) = 0) → (n = 0)))) | 623 |
| `nat.add.plus_eq_zero.right_zero` | ∀n. (natp(n) → ∀m. (natp(m) → (((n + m) = 0) → (m = 0)))) | 623 |
| `nat.add.plus_eq_zero_iff` | ∀n. (natp(n) → ∀m. (natp(m) → (((n + m) = 0) = ((n = 0) ∧ (m = 0))))) | 805 |
| `nat.add.plus_right_recursion` | ∀n. (natp(n) → ∀m. (natp(m) → ((n + succ(m)) = succ((n + m))))) | 44 |
| `nat.add.plus_right_recursion.plus_zero_right` | ∀n. (natp(n) → ((n + 0) = n)) | 44 |
| `nat.add.plus_swap` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ((n + (m + k)) = (m + (n + k)))))) | 655 |
| `nat.add.zero_plus_universal` | ∀n. (natp(n) → ((0 + n) = n)) | 52 |
| `nat.add.zero_plus_universal_short` | ∀n. (natp(n) → ((0 + n) = n)) | 47 |

## library/nat/basic

| theorem id | statement | steps |
|---|---|---|
| `nat.basic.nat_cases` | ∀n. (natp(n) → ((n = 0) ∨ ∃m. (n = succ(m)))) | 98 |
| `nat.basic.nat_cases_guarded` | ∀n. (natp(n) → ((n = 0) ∨ ∃m. (natp(m) ∧ (n = succ(m))))) | 167 |
| `nat.basic.nonzero_predecessor` | ∀n. (natp(n) → (¬(n = 0) → ∃m. (natp(m) ∧ (n = succ(m))))) | 225 |
| `nat.basic.predecessor_unique` | ∀n. ∀m. ∀k. ((n = succ(m)) → ((n = succ(k)) → (m = k))) | 75 |
| `nat.basic.succ_injective` | ∀n. ∀m. ((succ(n) = succ(m)) = (n = m)) | 35 |
| `nat.basic.succ_ne_zero` | ∀n. ¬(succ(n) = 0) | 40 |
| `nat.basic.succ_ne_zero.zero_ne_succ` | ∀n. ¬(0 = succ(n)) | 40 |

## library/nat/induction

| theorem id | statement | steps |
|---|---|---|
| `nat.induction.bounded_exists_empty` | ¬∃n. (natp(n) ∧ ((n < 0) ∧ P(n))) | 21 |
| `nat.induction.bounded_exists_succ` | ∀n. (natp(n) → (∃m. (natp(m) ∧ ((m < succ(n)) ∧ P(m))) = (∃m. (natp(m) ∧ ((m < n) ∧ P(m))) ∨ P(n)))) | 1026 |
| `nat.induction.bounded_forall_empty` | ∀n. (natp(n) → ((n < 0) → P(n))) | 20 |
| `nat.induction.bounded_forall_succ` | ∀n. (natp(n) → (∀m. (natp(m) → ((m < succ(n)) → P(m))) = (∀m. (natp(m) → ((m < n) → P(m))) ∧ P(n)))) | 963 |
| `nat.induction.bounded_prefix` | (B(∀, B(Φ(→, natp), C(B(Φ(→), C(≤)), B(P, I))), 0) → (∀n. (natp(n) → ∀m. (natp(m) → ((m ≤ succ(n)) → ((m ≤ n) ∨ (m = succ(n)))))) → (∀n. (natp(n) → (∀m. (natp(m) → ((m ≤ n) → P(m))) → P(succ(n)))) → ∀n. (natp(n) → P(n))))) | 188 |
| `nat.induction.bounded_prefix_closed_split` | (B(∀, B(Φ(→, natp), C(B(Φ(→), C(≤)), B(P, I))), 0) → (∀n. (natp(n) → (∀m. (natp(m) → ((m ≤ n) → P(m))) → P(succ(n)))) → ∀n. (natp(n) → P(n)))) | 1193 |
| `nat.induction.bounded_search` | (∀n. (natp(n) → (P(n) ∨ ¬P(n))) → ∀n. (natp(n) → (∃m. (natp(m) ∧ ((m ≤ n) ∧ P(m))) ∨ ∀m. (natp(m) → ((m ≤ n) → ¬P(m)))))) | 1628 |
| `nat.induction.decidable_least` | (∀n. (natp(n) → (P(n) ∨ ¬P(n))) → (∃n. (natp(n) ∧ P(n)) → ∃n. (natp(n) ∧ (P(n) ∧ ∀m. (natp(m) → ((m < n) → ¬P(m))))))) | 2272 |
| `nat.induction.double_induction` | (F(0, 0) → (∀n. (natp(n) → (F(n, 0) → F(succ(n), 0))) → (∀n. (natp(n) → ∀m. (natp(m) → (F(n, m) → F(n, succ(m))))) → ∀n. (natp(n) → ∀m. (natp(m) → F(n, m)))))) | 245 |
| `nat.induction.double_rows` | (B(∀, B(Φ(→, natp), C(B(B, B(F, I)), I)), 0) → (∀n. (natp(n) → (∀m. (natp(m) → F(n, m)) → ∀m. (natp(m) → F(succ(n), m)))) → ∀n. (natp(n) → ∀m. (natp(m) → F(n, m))))) | 7 |
| `nat.induction.finite_descent_sub` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ((m ≤ n) → ((k < m) → ((n - m) < (n - k))))))) | 2045 |
| `nat.induction.finite_descent_two` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ((n < m) → ((m < k) → (succ(succ(n)) ≤ k)))))) | 86 |
| `nat.induction.interval_induction` | (natp(k) → (P(k) → (∀n. (natp(n) → (P((k + n)) → P((k + succ(n))))) → ∀n. (natp(n) → ((k ≤ n) → P(n)))))) | 920 |
| `nat.induction.interval_induction_global_step` | (natp(k) → (P(k) → (∀n. (natp(n) → (P(n) → P(succ(n)))) → ∀n. (natp(n) → ((k ≤ n) → P(n)))))) | 975 |
| `nat.induction.offset_induction` | (natp(k) → (P(k) → (∀n. (natp(n) → (P((k + n)) → P((k + succ(n))))) → ∀n. (natp(n) → P((k + n)))))) | 69 |
| `nat.induction.strong_induction` | (∀n. (natp(n) → (∀m. (natp(m) → ((m < n) → P(m))) → P(n))) → ∀n. (natp(n) → P(n))) | 1500 |
| `nat.induction.succ_bound_split` | ∀n. (natp(n) → ∀m. (natp(m) → ((m ≤ succ(n)) → ((m ≤ n) ∨ (m = succ(n)))))) | 998 |

## library/nat/mul

| theorem id | statement | steps |
|---|---|---|
| `nat.mul.left_succ_mul` | ∀n. (natp(n) → ∀m. (natp(m) → ((succ(n) * m) = ((n * m) + m)))) | 1521 |
| `nat.mul.mul_assoc` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → (((n * m) * k) = (n * (m * k)))))) | 1079 |
| `nat.mul.mul_cancel_nonzero_left` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → (¬(k = 0) → (((k * n) = (k * m)) → (n = m)))))) | 5125 |
| `nat.mul.mul_cancel_nonzero_right` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → (¬(k = 0) → (((n * k) = (m * k)) → (n = m)))))) | 7352 |
| `nat.mul.mul_comm` | ∀n. (natp(n) → ∀m. (natp(m) → ((n * m) = (m * n)))) | 2013 |
| `nat.mul.mul_distrib_left` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → (((n + m) * k) = ((n * k) + (m * k)))))) | 3377 |
| `nat.mul.mul_distrib_right` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ((n * (m + k)) = ((n * m) + (n * k)))))) | 885 |
| `nat.mul.mul_eq_one_iff` | ∀n. (natp(n) → ∀m. (natp(m) → (((n * m) = succ(0)) = ((n = succ(0)) ∧ (m = succ(0)))))) | 9036 |
| `nat.mul.mul_eq_one_left` | ∀n. (natp(n) → ∀m. (natp(m) → (((n * m) = succ(0)) → (n = succ(0))))) | 6785 |
| `nat.mul.mul_le_mul` | ∀n. (natp(n) → ∀m. (natp(m) → ((n ≤ m) → ∀k. (natp(k) → ((n * k) ≤ (m * k)))))) | 104 |
| `nat.mul.mul_le_mul_left` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ((n ≤ m) → ((k * n) ≤ (k * m)))))) | 2285 |
| `nat.mul.mul_le_reflect_pos_left` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ((0 < k) → (((k * n) ≤ (k * m)) → (n ≤ m)))))) | 5063 |
| `nat.mul.mul_lt_pos` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ((n < m) → ((0 < k) → ((n * k) < (m * k))))))) | 1832 |
| `nat.mul.mul_lt_pos_left` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ((n < m) → ((0 < k) → ((k * n) < (k * m))))))) | 4039 |
| `nat.mul.mul_lt_reflect_pos_left` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ((0 < k) → (((k * n) < (k * m)) → (n < m)))))) | 6108 |
| `nat.mul.mul_one` | ∀n. (natp(n) → ((n * succ(0)) = n)) | 36 |
| `nat.mul.mul_order_reflect_pos_right` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ((0 < k) → (((n * k) < (m * k)) → (n < m)))))) | 13534 |
| `nat.mul.mul_order_reflect_pos_right.weak_right` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ((0 < k) → (((n * k) ≤ (m * k)) → (n ≤ m)))))) | 13534 |
| `nat.mul.mul_small_constants` | ∀n. (natp(n) → ((succ(succ(0)) * n) = (n + n))) | 2261 |
| `nat.mul.mul_small_constants.mul_one` | ∀n. (natp(n) → ((n * succ(0)) = n)) | 2261 |
| `nat.mul.mul_small_constants.mul_two` | ∀n. (natp(n) → ((n * succ(succ(0))) = (n + n))) | 2261 |
| `nat.mul.mul_small_constants.one_mul` | ∀n. (natp(n) → ((succ(0) * n) = n)) | 2261 |
| `nat.mul.mul_square_expand` | ∀n. (natp(n) → ∀m. (natp(m) → (((n + m) * (n + m)) = (((n * n) + (m * n)) + ((n * m) + (m * m)))))) | 4494 |
| `nat.mul.mul_sub_distrib_left` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ((k * (n - m)) = ((k * n) - (k * m)))))) | 5394 |
| `nat.mul.mul_sub_distrib_right` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → (((n - m) * k) = ((n * k) - (m * k)))))) | 7622 |
| `nat.mul.mul_two` | ∀n. (natp(n) → ((n * succ(succ(0))) = (n + n))) | 77 |
| `nat.mul.nonzero_product` | ∀n. ∀m. (natp(m) → (¬((n * m) = 0) → ¬(m = 0))) | 1508 |
| `nat.mul.nonzero_product.nonzero_left` | ∀n. ∀m. (natp(m) → (¬((n * m) = 0) → ¬(n = 0))) | 1508 |
| `nat.mul.nonzero_product.product_nonzero` | ∀n. (natp(n) → ∀m. (natp(m) → (¬(n = 0) → (¬(m = 0) → ¬((n * m) = 0))))) | 1508 |
| `nat.mul.positive_product` | ∀n. (natp(n) → ∀m. (natp(m) → ((0 < n) → ((0 < m) → (0 < (n * m)))))) | 2049 |
| `nat.mul.positive_product.positive_left` | ∀n. (natp(n) → ∀m. (natp(m) → ((0 < (n * m)) → (0 < n)))) | 2049 |
| `nat.mul.positive_product.positive_right` | ∀n. (natp(n) → ∀m. (natp(m) → ((0 < (n * m)) → (0 < m)))) | 2049 |
| `nat.mul.zero_mul` | ∀n. (natp(n) → ((0 * n) = 0)) | 76 |
| `nat.mul.zero_product` | ∀n. (natp(n) → ∀m. (natp(m) → (((n * m) = 0) → ((m = 0) ∨ (n = 0))))) | 759 |
| `nat.mul.zero_product_converse` | ∀n. ∀m. (natp(m) → (((m = 0) ∨ (n = 0)) → ((n * m) = 0))) | 151 |
| `nat.mul.zero_product_iff` | ∀n. (natp(n) → ∀m. (natp(m) → (((n * m) = 0) = ((m = 0) ∨ (n = 0))))) | 1050 |

## library/nat/order

| theorem id | statement | steps |
|---|---|---|
| `nat.order.eq_decidable` | ∀n. (natp(n) → ∀m. (natp(m) → ((n = m) ∨ ¬(n = m)))) | 710 |
| `nat.order.le_exists_add` | ∀n. (natp(n) → ∀m. (natp(m) → ((n ≤ m) = ∃k. ((n + k) = m)))) | 767 |
| `nat.order.le_exists_add_guarded` | ∀n. (natp(n) → ∀m. (natp(m) → ((n ≤ m) = ∃k. (natp(k) ∧ ((n + k) = m))))) | 1710 |
| `nat.order.le_iff_lt_or_eq` | ∀n. (natp(n) → ∀m. (natp(m) → ((n ≤ m) = ((n < m) ∨ (n = m))))) | 710 |
| `nat.order.le_self_plus` | ∀n. (natp(n) → ∀m. (natp(m) → (n ≤ (n + m)))) | 76 |
| `nat.order.le_total` | ∀n. (natp(n) → ∀m. (natp(m) → ((n ≤ m) ∨ (m ≤ n)))) | 319 |
| `nat.order.le_trans` | ∀n. ∀m. ∀k. ((n ≤ m) → ((m ≤ k) → (n ≤ k))) | 49 |
| `nat.order.le_zero_iff` | ∀n. ((n ≤ 0) = (n = 0)) | 26 |
| `nat.order.lt_asym` | ∀n. (natp(n) → ∀m. ((n < m) → ¬(m < n))) | 437 |
| `nat.order.lt_exists_add_guarded` | ∀n. (natp(n) → ∀m. (natp(m) → ((n < m) = ∃k. (natp(k) ∧ ((n + succ(k)) = m))))) | 2027 |
| `nat.order.lt_irrefl` | ∀n. (natp(n) → ¬(n < n)) | 159 |
| `nat.order.lt_succ_iff` | ∀n. ∀m. ((n < succ(m)) = (n ≤ m)) | 67 |
| `nat.order.lt_succ_iff.lt_iff_succ_le` | ∀n. ∀m. ((n < m) = (succ(n) ≤ m)) | 67 |
| `nat.order.lt_trans` | ∀n. ∀m. ∀k. ((n < m) → ((m < k) → (n < k))) | 179 |
| `nat.order.lt_trans.le_lt_trans` | ∀n. ∀m. ∀k. ((n ≤ m) → ((m < k) → (n < k))) | 179 |
| `nat.order.lt_trans.lt_le_trans` | ∀n. ∀m. ∀k. ((n < m) → ((m ≤ k) → (n < k))) | 179 |
| `nat.order.not_le_iff_lt` | ∀n. (natp(n) → ∀m. (natp(m) → (¬(n ≤ m) = (m < n)))) | 711 |
| `nat.order.not_lt_iff_le` | ∀n. (natp(n) → ∀m. (natp(m) → (¬(n < m) = (m ≤ n)))) | 1145 |
| `nat.order.order_decidable` | ∀n. (natp(n) → ∀m. (natp(m) → ((n < m) ∨ ¬(n < m)))) | 2513 |
| `nat.order.order_decidable.le_decidable` | ∀n. (natp(n) → ∀m. (natp(m) → ((n ≤ m) ∨ ¬(n ≤ m)))) | 2513 |
| `nat.order.plus_eq_le` | (natp(a) → (natp(k) → (natp(b) → (((a + k) = b) → (a ≤ b))))) | 817 |
| `nat.order.plus_le_cancel_iff` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ((n ≤ m) = ((k + n) ≤ (k + m)))))) | 153 |
| `nat.order.plus_le_cancel_iff.right_iff` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ((n ≤ m) = ((n + k) ≤ (m + k)))))) | 153 |
| `nat.order.plus_lt_cancel_iff` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ((n < m) = ((k + n) < (k + m)))))) | 880 |
| `nat.order.plus_lt_cancel_iff.right_iff` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ((n < m) = ((n + k) < (m + k)))))) | 880 |
| `nat.order.plus_lt_plus` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ((n < m) → ((n + k) < (m + k)))))) | 216 |
| `nat.order.positive_ne_zero` | ∀n. ((0 < n) → ¬(n = 0)) | 21 |
| `nat.order.succ_le_iff` | ∀n. ∀m. ((succ(n) ≤ succ(m)) = (n ≤ m)) | 33 |
| `nat.order.trichotomy` | ∀n. (natp(n) → ∀m. (natp(m) → ((n < m) ∨ ((n = m) ∨ (m < n))))) | 416 |
| `nat.order.trichotomy_exclusive` | ∀n. (natp(n) → ∀m. (natp(m) → ((n < m) → ¬(m < n)))) | 797 |
| `nat.order.trichotomy_exclusive.eq_excludes_gt` | ∀n. (natp(n) → ∀m. (natp(m) → ((n = m) → ¬(m < n)))) | 797 |
| `nat.order.trichotomy_exclusive.eq_excludes_lt` | ∀n. (natp(n) → ∀m. (natp(m) → ((n = m) → ¬(n < m)))) | 797 |
| `nat.order.zero_lt_iff` | ∀n. (natp(n) → ((0 < n) = ¬(n = 0))) | 193 |

## library/nat/sub

| theorem id | statement | steps |
|---|---|---|
| `nat.sub.plus_sub_cancel` | ∀n. (natp(n) → ∀m. (natp(m) → (((n + m) - m) = n))) | 111 |
| `nat.sub.plus_sub_cancel_left` | ∀n. (natp(n) → ∀m. (natp(m) → (((n + m) - n) = m))) | 497 |
| `nat.sub.sub_add` | ∀n. (natp(n) → ∀m. (natp(m) → ((m ≤ n) → ((m + (n - m)) = n)))) | 562 |
| `nat.sub.sub_add_common` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → (((n + k) - (m + k)) = (n - m))))) | 153 |
| `nat.sub.sub_add_recover_right` | ∀n. (natp(n) → ∀m. (natp(m) → ((m ≤ n) → (((n - m) + m) = n)))) | 967 |
| `nat.sub.sub_eq_iff_add` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ((m ≤ n) → (((n - m) = k) = (n = (m + k))))))) | 1241 |
| `nat.sub.sub_eq_zero_iff` | ∀n. (natp(n) → ∀m. (natp(m) → (((m - n) = 0) = (m ≤ n)))) | 416 |
| `nat.sub.sub_le_iff` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → (((n - m) ≤ k) = (n ≤ (m + k)))))) | 1604 |
| `nat.sub.sub_le_self` | ∀n. (natp(n) → ∀m. (natp(m) → ((n - m) ≤ n))) | 2038 |
| `nat.sub.sub_monotone` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ((m ≤ k) → ((n - k) ≤ (n - m)))))) | 1945 |
| `nat.sub.sub_monotone.minuend_monotone` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → ((n ≤ k) → ((n - m) ≤ (k - m)))))) | 1945 |
| `nat.sub.sub_positive_iff` | ∀n. (natp(n) → ∀m. (natp(m) → ((0 < (n - m)) = (m < n)))) | 1475 |
| `nat.sub.sub_sub_add` | ∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → (((m - n) - k) = (m - (n + k)))))) | 643 |
