# ZFC Set Library 1.0 theorem index

Generated from [`library/set/catalog.json`](../library/set/catalog.json) by
`tools/build_set_catalog.py`; do not edit by hand.  Each export is a
closed theorem replayed by the kernel, with module, theory, canonical
RPN, conservative primitive axiom footprint and independent clients.

Status: **released**; scope: **ZF/ZFC Z0-Z4**; extensions: **in-progress**.
(39 exports over 23 modules: 34 ZF, 5 ZFC.)

## Fixed axioms and positive/negative evidence

### `ax_ext` — Z1 (ZF, ZFC)
- positive: `library/set/empty_unique.zp`
- negative: `crates/zeta-core/tests/set_axioms.rs::set_axioms_are_rejected_in_pa_without_pollution`, `crates/zeta-core/tests/set_axioms.rs::set_axioms_reject_prop_and_function_arguments_and_roll_back`

### `ax_empty` — Z1 (ZF, ZFC)
- positive: `library/set/empty_exists_unique.zp`
- negative: `crates/zeta-core/tests/set_axioms.rs::set_axioms_are_rejected_in_pa_without_pollution`, `crates/zeta-core/tests/set_axioms.rs::set_axioms_reject_prop_and_function_arguments_and_roll_back`

### `ax_pair` — Z1 (ZF, ZFC)
- positive: `library/set/pair_unique.zp`, `library/set/singleton_exists.zp`
- negative: `crates/zeta-core/tests/set_axioms.rs::set_axioms_are_rejected_in_pa_without_pollution`, `crates/zeta-core/tests/set_axioms.rs::set_axioms_reject_prop_and_function_arguments_and_roll_back`

### `ax_sep` — Z2 (ZF, ZFC)
- positive: `library/set/intersection.zp`, `library/set/russell.zp`
- negative: `crates/zeta-core/tests/separation_replacement.rs::non_first_order_predicates_and_relations_are_rejected`, `crates/zeta-core/tests/separation_replacement.rs::k_erased_hidden_parameters_are_scanned_before_erasure`, `crates/zeta-core/tests/separation_replacement.rs::mode_budget_exhaustion_is_reported_and_rolled_back`

### `ax_repl` — Z2 (ZF, ZFC)
- positive: `library/set/replacement_singleton.zp`
- negative: `crates/zeta-core/tests/separation_replacement.rs::non_first_order_predicates_and_relations_are_rejected`, `crates/zeta-core/tests/separation_replacement.rs::k_erased_hidden_parameters_are_scanned_before_erasure`, `crates/zeta-core/tests/separation_replacement.rs::mode_budget_exhaustion_is_reported_and_rolled_back`

### `ax_union` — Z3 (ZF, ZFC)
- positive: `library/set/union.zp`, `library/set/cartesian.zp`
- negative: `crates/zeta-core/tests/zf_axioms.rs::set_axioms_are_rejected_in_pa_before_sort_inference`, `crates/zeta-core/tests/zf_axioms.rs::invalid_sort_arguments_reject_with_rollback`

### `ax_power` — Z3 (ZF, ZFC)
- positive: `library/set/power.zp`, `library/set/cartesian.zp`
- negative: `crates/zeta-core/tests/zf_axioms.rs::set_axioms_are_rejected_in_pa_before_sort_inference`, `crates/zeta-core/tests/zf_axioms.rs::invalid_sort_arguments_reject_with_rollback`

### `ax_infinity` — Z3 (ZF, ZFC)
- positive: `library/set/infinity.zp`, `library/set/omega.zp`
- negative: `crates/zeta-core/tests/zf_axioms.rs::set_axioms_are_rejected_in_pa_before_sort_inference`, `crates/zeta-core/tests/zf_axioms.rs::invalid_sort_arguments_reject_with_rollback`

### `ax_foundation` — Z3 (ZF, ZFC)
- positive: `library/set/foundation.zp`
- negative: `crates/zeta-core/tests/zf_axioms.rs::set_axioms_are_rejected_in_pa_before_sort_inference`, `crates/zeta-core/tests/zf_axioms.rs::invalid_sort_arguments_reject_with_rollback`

### `ax_choice` — Z4 (ZFC)
- positive: `library/set/choice.zp`, `examples/set/choice_client.zp`
- negative: `crates/zeta-core/tests/choice.rs::choice_is_rejected_in_pa_and_zf_before_sort_inference`, `crates/zeta-syntax/tests/z4_choice.rs::pa_and_zf_script_calls_reject_choice_with_theory_diagnostics`, `crates/zeta-syntax/tests/z4_choice.rs::zf_cannot_import_a_zfc_choice_script_but_zfc_can_use_a_zf_import`

## Exports

## library/set

### `set.cantor.diagonal_in_power` (`diagonal_in_power`, ZF)

- statement: ∀x. ∀y. ∀z. (∀z. ((z ∈ y) = ∀y. ((y ∈ z) → (y ∈ x))) → ∃w. ((w ∈ y) ∧ ∀y. ((y ∈ w) = ((y ∈ x) ∧ ¬∃x. (∃w. ((w ∈ z) ∧ ∀z. ((z ∈ w) = (∀x. ((x ∈ z) = (x = y)) ∨ ∀w. ((w ∈ z) = ((w = y) ∨ (w = x)))))) ∧ (y ∈ x))))))
- module: `library/set/cantor.zp`
- canonical RPN: `((∀ ((∀ B) ((S ((B B) ((→ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((∀ B) (((S ((→ B) (∈ C) B) B) C) (∈ C) B) B) B) B) B) B) B) (((∃ B) B) (((B (S ((∧ B) (∈ C) B) B) B) C) ((B (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∧ B) (∈ C) B) B) B) (B I C) C) B) B) B) ((C ((→ B) ((∃ B) ((S ((S B) (((∧ B) B) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) S) B) B) C) B) B) B) B) ∈ C) B) B) B) False C) C) B) B) S) B) B) ∀)`
- steps: 11801
- conservative axioms: `ax_B`, `ax_C`, `ax_I`, `ax_S`, `ax_and_intro`, `ax_and_left`, `ax_eq_refl`, `ax_eq_sym`, `ax_ex_intro`, `ax_forall_inst`, `ax_iff_left`, `ax_iff_right`, `ax_sep`
- independent clients: `examples/set/cantor_client.zp`, `examples/set/cantor_zfc_client.zp`

### `set.cantor` (`cantor_no_surjection`, ZF)

- statement: ∀x. ∀y. ∀z. (∀z. ((z ∈ y) = ∀y. ((y ∈ z) → (y ∈ x))) → ¬((∀w. ((w ∈ z) → ∃z. ((z ∈ x) ∧ ∃x. ((x ∈ y) ∧ ∀y. ((y ∈ w) = (∀x. ((x ∈ y) = (x = z)) ∨ ∀w. ((w ∈ y) = ((w = z) ∨ (w = x)))))))) ∧ ∀w. ((w ∈ x) → ∃x. (((x ∈ y) ∧ ∃y. ((y ∈ z) ∧ ∀z. ((z ∈ y) = (∀x. ((x ∈ z) = (x = w)) ∨ ∀y. ((y ∈ z) = ((y = w) ∨ (y = x))))))) ∧ ∀x0. (((x0 ∈ y) ∧ ∃x. ((x ∈ z) ∧ ∀y. ((y ∈ x) = (∀x. ((x ∈ y) = (x = w)) ∨ ∀x. ((x ∈ y) = ((x = w) ∨ (x = x0))))))) → (x0 = x))))) ∧ ∀w. ((w ∈ y) → ∃y. ((y ∈ x) ∧ ∃x. ((x ∈ z) ∧ ∀z. ((z ∈ x) = (∀x. ((x ∈ z) = (x = y)) ∨ ∀x. ((x ∈ z) = ((x = y) ∨ (x = w))))))))))
- module: `library/set/cantor.zp`
- canonical RPN: `((∀ ((∀ B) ((S ((B B) ((→ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((∀ B) (((S ((→ B) (∈ C) B) B) C) (∈ C) B) B) B) B) B) B) B) ((C ((C B) (((→ B) B) (C (((S ((S B) (((∧ B) B) ((S ((S B) (((∧ B) B) (((∀ B) B) ((B (B (S ((→ B) (∈ C) B) B) B) B) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∀ B) B) ((B (B (S ((= B) (∈ C) B) B) B) B) ((B (S ((∨ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) S) C) B) C) B) C) B) C) B) B) B) B) (((∀ B) B) (((B (S ((→ B) (∈ C) B) B) B) C) (((∃ B) B) ((S ((S B) (((S B) B) ((((∧ B) B) B) (((B (S ((∧ B) (∈ C) B) B) B) C) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) S) B) B) C) B) B) B) B) B) B) ((((∀ B) B) B) ((C ((C B) (((B B) B) (((S B) B) ((((→ B) B) B) (((B (S ((∧ B) (∈ C) B) B) B) C) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) S) B) B) C) B) B) B) B) B) B) B) (= C) C) B) S) B) B) B) S) B) B) B) (((∀ B) B) ((((S ((→ B) (∈ C) B) B) C) B) (((∃ B) B) (((B (S ((∧ B) (∈ C) B) B) B) C) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) (((S ((∨ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) S) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) (((S ((∨ B) (= C) B) B) C) (= C) B) B) B) B) B) B) C) B) B) B) B) B) S) C) B) B) B) B) False C) S) B) B) ∀)`
- steps: 11801
- conservative axioms: `ax_B`, `ax_C`, `ax_I`, `ax_S`, `ax_and_intro`, `ax_and_left`, `ax_and_right`, `ax_eq_refl`, `ax_eq_sym`, `ax_eq_trans`, `ax_ex_intro`, `ax_forall_inst`, `ax_iff_intro`, `ax_iff_left`, `ax_iff_right`, `ax_or_elim`, `ax_or_intro_left`, `ax_or_intro_right`, `ax_pair`, `ax_sep`
- independent clients: `examples/set/cantor_client.zp`, `examples/set/cantor_zfc_client.zp`

### `set.cartesian` (`cartesian_exists`, ZF)

- statement: ∀x. ∀y. ∃z. ∀w. ((w ∈ z) = ∃z. ((z ∈ x) ∧ ∃x. ((x ∈ y) ∧ ∀y. ((y ∈ w) = (∀x. ((x ∈ y) = (x = z)) ∨ ∀w. ((w ∈ y) = ((w = z) ∨ (w = x))))))))
- module: `library/set/cartesian.zp`
- canonical RPN: `((∀ ((∃ B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∀ B) B) ((B (B (S ((= B) (∈ C) B) B) B) B) ((B (S ((∨ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) S) C) B) C) B) C) B) B) B) B) B) ∀)`
- steps: 8023
- conservative axioms: `ax_B`, `ax_C`, `ax_I`, `ax_S`, `ax_and_intro`, `ax_and_left`, `ax_and_right`, `ax_eq_refl`, `ax_eq_sym`, `ax_eq_trans`, `ax_ex_intro`, `ax_forall_inst`, `ax_iff_intro`, `ax_iff_left`, `ax_iff_right`, `ax_or_elim`, `ax_or_intro_left`, `ax_or_intro_right`, `ax_pair`, `ax_power`, `ax_sep`, `ax_union`
- independent clients: `examples/set/cartesian_client.zp`, `examples/set/choice_client.zp`, `examples/set/choice_duplicate_fibers_client.zp`, `examples/set/choice_empty_index_client.zp`

### `set.choice.choice_selector_exists` (`choice_selector_exists`, ZFC)

- statement: ∀x. ((∀y. ((y ∈ x) → ∃x. (x ∈ y)) ∧ ∀y. ((y ∈ x) → ∀z. ((z ∈ x) → ((y = z) ∨ ¬∃x. ((x ∈ y) ∧ (x ∈ z)))))) → ∃y. ∀z. ((z ∈ x) → ∃x. (((x ∈ z) ∧ (x ∈ y)) ∧ ∀w. (((w ∈ z) ∧ (w ∈ y)) → (w = x)))))
- module: `library/set/choice.zp`
- canonical RPN: `(((→ ((∧ (∀ ((S ((→ B) (∈ C) B) B) (∃ (∈ C) B) C) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∀ B) ((B (S ((→ B) (∈ C) B) B) B) ((S ((∨ B) = B) B) ((C ((→ B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) (∈ C) C) B) B) B) False C) S) C) B) S) B) S) B) (∃ ((∀ B) ((B (S ((→ B) (∈ C) B) B) B) ((∃ B) ((S ((S B) (((∧ B) B) (((S ((∧ B) (∈ C) B) B) C) (∈ C) B) B) B) B) (((∀ B) B) ((C ((B B) ((S B) (((→ B) B) (((S ((∧ B) (∈ C) B) B) C) (∈ C) B) B) B) B) B) (= C) C) B) S) B) C) B) B) S) ∀)`
- steps: 992
- conservative axioms: `ax_B`, `ax_S`, `ax_choice`, `ax_eq_refl`, `ax_eq_sym`
- independent clients: `examples/set/choice_selector_client.zp`

### `set.choice.selector_restrict_union` (`selector_restrict_union`, ZFC)

- statement: ∀x. ∀y. ∀z. (∀z. ((z ∈ y) = ∃y. ((y ∈ x) ∧ (z ∈ y))) → (∀y. ((y ∈ x) → ∃x. (((x ∈ y) ∧ (x ∈ z)) ∧ ∀w. (((w ∈ y) ∧ (w ∈ z)) → (w = x)))) → ∃z. (∀y. ((y ∈ x) → ∃x. (((x ∈ y) ∧ (x ∈ z)) ∧ ∀w. (((w ∈ y) ∧ (w ∈ z)) → (w = x)))) ∧ ∀x. ((x ∈ z) → (x ∈ y)))))
- module: `library/set/choice.zp`
- canonical RPN: `((∀ ((∀ B) ((S ((B B) ((→ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ∈ C) B) B) B) B) B) B) ((B (C ((→ B) ((∀ B) ((B (S ((→ B) (∈ C) B) B) B) ((∃ B) ((S ((S B) (((∧ B) B) (((S ((∧ B) (∈ C) B) B) C) (∈ C) B) B) B) B) (((∀ B) B) ((C ((B B) ((S B) (((→ B) B) (((S ((∧ B) (∈ C) B) B) C) (∈ C) B) B) B) B) B) (= C) C) B) S) B) C) B) B) B) B) ((∃ B) ((B (S ((∧ B) ((∀ B) ((B (S ((→ B) (∈ C) B) B) B) ((∃ B) ((S ((S B) (((∧ B) B) (((S ((∧ B) (∈ C) B) B) C) (∈ C) B) B) B) B) (((∀ B) B) ((C ((B B) ((S B) (((→ B) B) (((S ((∧ B) (∈ C) B) B) C) (∈ C) B) B) B) B) B) (= C) C) B) S) B) C) B) B) B) B) (((∀ B) ((B (S ((→ B) (∈ C) B) B) B) (∈ C) C) B) C) C) B) S) S) B) B) ∀)`
- steps: 992
- conservative axioms: `ax_B`, `ax_C`, `ax_I`, `ax_S`, `ax_and_intro`, `ax_and_left`, `ax_and_right`, `ax_eq_refl`, `ax_eq_sym`, `ax_ex_intro`, `ax_forall_inst`, `ax_iff_left`, `ax_iff_right`, `ax_sep`
- independent clients: `examples/set/choice_selector_client.zp`

### `set.choice.choice_selector_in_given_union` (`choice_selector_in_given_union`, ZFC)

- statement: ∀x. ∀y. ((∀y. ((y ∈ x) → ∃x. (x ∈ y)) ∧ ∀y. ((y ∈ x) → ∀z. ((z ∈ x) → ((y = z) ∨ ¬∃x. ((x ∈ y) ∧ (x ∈ z)))))) → (∀z. ((z ∈ y) = ∃y. ((y ∈ x) ∧ (z ∈ y))) → ∃z. (∀y. ((y ∈ x) → ∃x. (((x ∈ y) ∧ (x ∈ z)) ∧ ∀w. (((w ∈ y) ∧ (w ∈ z)) → (w = x)))) ∧ ∀x. ((x ∈ z) → (x ∈ y)))))
- module: `library/set/choice.zp`
- canonical RPN: `((∀ ((B (→ ((∧ (∀ ((S ((→ B) (∈ C) B) B) (∃ (∈ C) B) C) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∀ B) ((B (S ((→ B) (∈ C) B) B) B) ((S ((∨ B) = B) B) ((C ((→ B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) (∈ C) C) B) B) B) False C) S) C) B) S) B) S) B) B) ((S ((→ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ∈ C) B) B) B) B) B) ((∃ B) ((B (S ((∧ B) ((∀ B) ((B (S ((→ B) (∈ C) B) B) B) ((∃ B) ((S ((S B) (((∧ B) B) (((S ((∧ B) (∈ C) B) B) C) (∈ C) B) B) B) B) (((∀ B) B) ((C ((B B) ((S B) (((→ B) B) (((S ((∧ B) (∈ C) B) B) C) (∈ C) B) B) B) B) B) (= C) C) B) S) B) C) B) B) B) B) (((∀ B) ((B (S ((→ B) (∈ C) B) B) B) (∈ C) C) B) C) C) B) S) S) B) ∀)`
- steps: 992
- conservative axioms: `ax_B`, `ax_C`, `ax_I`, `ax_S`, `ax_and_intro`, `ax_and_left`, `ax_and_right`, `ax_choice`, `ax_eq_refl`, `ax_eq_sym`, `ax_ex_intro`, `ax_forall_inst`, `ax_iff_left`, `ax_iff_right`, `ax_sep`
- independent clients: `examples/set/choice_selector_client.zp`

### `set.choice` (`choice_selector_in_union`, ZFC)

- statement: ∀x. ((∀y. ((y ∈ x) → ∃x. (x ∈ y)) ∧ ∀y. ((y ∈ x) → ∀z. ((z ∈ x) → ((y = z) ∨ ¬∃x. ((x ∈ y) ∧ (x ∈ z)))))) → ∃y. ∃z. (∀y. ((y ∈ x) → ∃x. (((x ∈ y) ∧ (x ∈ z)) ∧ ∀w. (((w ∈ y) ∧ (w ∈ z)) → (w = x)))) ∧ ∀x. ((x ∈ z) → (x ∈ y))))
- module: `library/set/choice.zp`
- canonical RPN: `(((→ ((∧ (∀ ((S ((→ B) (∈ C) B) B) (∃ (∈ C) B) C) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∀ B) ((B (S ((→ B) (∈ C) B) B) B) ((S ((∨ B) = B) B) ((C ((→ B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) (∈ C) C) B) B) B) False C) S) C) B) S) B) S) B) (∃ ((∃ B) ((B (S ((∧ B) ((∀ B) ((B (S ((→ B) (∈ C) B) B) B) ((∃ B) ((S ((S B) (((∧ B) B) (((S ((∧ B) (∈ C) B) B) C) (∈ C) B) B) B) B) (((∀ B) B) ((C ((B B) ((S B) (((→ B) B) (((S ((∧ B) (∈ C) B) B) C) (∈ C) B) B) B) B) B) (= C) C) B) S) B) C) B) B) B) B) (((∀ B) ((B (S ((→ B) (∈ C) B) B) B) (∈ C) C) B) C) C) B) B) S) ∀)`
- steps: 992
- conservative axioms: `ax_B`, `ax_C`, `ax_I`, `ax_S`, `ax_and_intro`, `ax_and_left`, `ax_and_right`, `ax_choice`, `ax_eq_refl`, `ax_eq_sym`, `ax_ex_intro`, `ax_forall_inst`, `ax_iff_left`, `ax_iff_right`, `ax_sep`, `ax_union`
- independent clients: `examples/set/choice_selector_client.zp`

### `set.choice_function` (`choice_function_exists`, ZFC)

- statement: ∀x. ∀y. ∀z. (∀w. ((w ∈ y) → ∃y. (((y ∈ z) ∧ ∃z. ((z ∈ x) ∧ ∀x. ((x ∈ z) = (∀y. ((y ∈ x) = (y = w)) ∨ ∀z. ((z ∈ x) = ((z = w) ∨ (z = y))))))) ∧ (∃x. (x ∈ y) ∧ ∀x0. (((x0 ∈ z) ∧ ∃y. ((y ∈ x) ∧ ∀x. ((x ∈ y) = (∀y. ((y ∈ x) = (y = w)) ∨ ∀y. ((y ∈ x) = ((y = w) ∨ (y = x0))))))) → (x0 = y))))) → ∃z. (∀w. ((w ∈ y) → ∃y. (∃z. ((z ∈ x) ∧ ∀x. ((x ∈ z) = (∀y. ((y ∈ x) = (y = w)) ∨ ∀z. ((z ∈ x) = ((z = w) ∨ (z = y)))))) ∧ ∃x. (((x ∈ y) ∧ ∃y. ((y ∈ z) ∧ ∀z. ((z ∈ y) = (∀x. ((x ∈ z) = (x = w)) ∨ ∀y. ((y ∈ z) = ((y = w) ∨ (y = x))))))) ∧ ∀x0. (((x0 ∈ y) ∧ ∃x. ((x ∈ z) ∧ ∀y. ((y ∈ x) = (∀x. ((x ∈ y) = (x = w)) ∨ ∀x. ((x ∈ y) = ((x = w) ∨ (x = x0))))))) → (x0 = x))))) ∧ ∀w. ((w ∈ y) → ∀y. (∃x. ((x ∈ z) ∧ ∀z. ((z ∈ x) = (∀x. ((x ∈ z) = (x = w)) ∨ ∀x. ((x ∈ z) = ((x = w) ∨ (x = y)))))) → ∃z. (∃y. ((y ∈ x) ∧ ∀x. ((x ∈ y) = (∀y. ((y ∈ x) = (y = w)) ∨ ∀y. ((y ∈ x) = ((y = w) ∨ (y = z)))))) ∧ (y ∈ z))))))
- module: `library/set/choice_function.zp`
- canonical RPN: `((∀ ((∀ B) ((S ((C B) (((→ B) B) (((∀ B) B) (((B (S ((→ B) (∈ C) B) B) B) C) (((∃ B) B) ((S ((S B) (((S B) B) ((((∧ B) B) B) (((B (S ((∧ B) (∈ C) B) B) B) C) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) S) B) B) C) B) B) B) B) B) B) (((((∧ (∃ (∈ C) B) B) S) B) B) ((((∀ B) B) B) ((C ((C B) (((B B) B) (((S B) B) ((((→ B) B) B) (((B (S ((∧ B) (∈ C) B) B) B) C) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) S) B) B) C) B) B) B) B) B) B) B) (= C) C) B) B) S) B) B) B) B) B) B) ((∃ B) ((S ((S B) (((∧ B) B) (((∀ B) B) (((B (S ((→ B) (∈ C) B) B) B) C) (((∃ B) B) ((B (S ((S B) (((∧ B) B) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) S) B) B) C) B) B) B) B) B) (((∃ B) B) ((S ((S B) (((S B) B) ((((∧ B) B) B) ((((S ((∧ B) (∈ C) B) B) C) B) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) S) B) B) C) B) B) B) B) B) B) ((((∀ B) B) B) ((C ((C B) (((B B) B) (((S B) B) ((((→ B) B) B) ((((S ((∧ B) (∈ C) B) B) C) B) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) S) B) B) C) B) B) B) B) B) B) B) (= C) C) B) S) B) C) B) B) B) B) B) B) (((∀ B) B) (((B (S ((→ B) (∈ C) B) B) B) C) (((∀ B) B) (((S ((S B) (((→ B) B) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) S) B) B) C) B) B) B) B) C) (((∃ B) B) ((C ((B B) ((S B) (((∧ B) B) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) S) B) B) C) B) B) B) B) B) ∈ C) B) B) B) B) B) S) B) S) B) B) ∀)`
- steps: 26281
- conservative axioms: `ax_B`, `ax_C`, `ax_I`, `ax_S`, `ax_and_intro`, `ax_and_left`, `ax_and_right`, `ax_choice`, `ax_eq_refl`, `ax_eq_sym`, `ax_eq_trans`, `ax_ex_intro`, `ax_ext`, `ax_forall_inst`, `ax_iff_intro`, `ax_iff_left`, `ax_iff_right`, `ax_imp_1`, `ax_lem`, `ax_or_elim`, `ax_or_intro_left`, `ax_or_intro_right`, `ax_pair`, `ax_power`, `ax_sep`, `ax_union`
- independent clients: `examples/set/choice_client.zp`, `examples/set/choice_duplicate_fibers_client.zp`, `examples/set/choice_empty_index_client.zp`

### `set.empty_exists_unique` (`empty_exists_unique`, ZF)

- statement: ∃x. (∀y. ¬(y ∈ x) ∧ ∀y. (∀x. ¬(x ∈ y) → (y = x)))
- module: `library/set/empty_exists_unique.zp`
- canonical RPN: `(((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) (∀ (((→ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (= C) B) B) S) ∃)`
- steps: 223
- conservative axioms: `ax_B`, `ax_C`, `ax_S`, `ax_and_intro`, `ax_empty`, `ax_eq_refl`, `ax_eq_sym`, `ax_ex_intro`, `ax_ext`, `ax_false_elim`, `ax_forall_inst`, `ax_iff_intro`
- independent clients: `examples/m0/empty_witness.zp`, `examples/m0/unique_witness.zp`, `examples/set/empty_chain_client.zp`

### `set.empty_unique` (`empty_unique`, ZF)

- statement: ∀x. ∀y. (∀y. ¬(y ∈ x) → (∀x. ¬(x ∈ y) → (x = y)))
- module: `library/set/empty_unique.zp`
- canonical RPN: `((∀ ((B (→ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) B) (((→ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) = B) S) B) ∀)`
- steps: 118
- conservative axioms: `ax_B`, `ax_C`, `ax_S`, `ax_eq_refl`, `ax_eq_sym`, `ax_ext`, `ax_false_elim`, `ax_forall_inst`, `ax_iff_intro`
- independent clients: `examples/m0/empty_witness.zp`, `examples/m0/unique_witness.zp`, `examples/set/empty_chain_client.zp`, `examples/set/omega_client.zp`, `examples/set/omega_induction_client.zp`

### `set.foundation.foundation_regular` (`foundation_regular`, ZF)

- statement: ∀x. (∃y. (y ∈ x) → ∃y. ((y ∈ x) ∧ ¬∃z. ((z ∈ y) ∧ (z ∈ x))))
- module: `library/set/foundation.zp`
- canonical RPN: `(((→ (∃ (∈ C) B) B) (∃ ((S ((∧ B) (∈ C) B) B) ((C ((→ B) ((∃ B) (((S ((∧ B) (∈ C) B) B) C) (∈ C) B) B) B) B) False C) S) B) S) ∀)`
- steps: 315
- conservative axioms: `ax_B`, `ax_C`, `ax_S`, `ax_eq_sym`, `ax_foundation`
- independent clients: `examples/set/foundation_client.zp`

### `set.foundation` (`no_self_membership`, ZF)

- statement: ∀x. ¬(x ∈ x)
- module: `library/set/foundation.zp`
- canonical RPN: `(((→ (∈ I S) B) False C) ∀)`
- steps: 315
- conservative axioms: `ax_B`, `ax_C`, `ax_I`, `ax_S`, `ax_and_intro`, `ax_and_left`, `ax_and_right`, `ax_eq_refl`, `ax_eq_sym`, `ax_eq_trans`, `ax_ex_intro`, `ax_forall_inst`, `ax_foundation`, `ax_iff_intro`, `ax_iff_left`, `ax_iff_right`, `ax_or_elim`, `ax_or_intro_left`, `ax_pair`
- independent clients: `examples/set/foundation_client.zp`

### `set.infinity.infinity_exists` (`infinity_exists`, ZF)

- statement: ∃x. (∃y. (∀x. ¬(x ∈ y) ∧ (y ∈ x)) ∧ ∀y. ((y ∈ x) → ∃z. ((z ∈ x) ∧ ∀x. ((x ∈ z) = ((x ∈ y) ∨ (x = y))))))
- module: `library/set/infinity.zp`
- canonical RPN: `(((∧ (∃ (((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (∈ C) B) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) C) B) S) B) S) ∃)`
- steps: 358
- conservative axioms: `ax_infinity`
- independent clients: `examples/set/infinity_client.zp`, `examples/set/omega_client.zp`, `examples/set/omega_induction_client.zp`

### `set.infinity.succ_unique` (`succ_unique`, ZF)

- statement: ∀x. ∀y. ∀z. (∀z. ((z ∈ y) = ((z ∈ x) ∨ (z = x))) → (∀y. ((y ∈ z) = ((y ∈ x) ∨ (y = x))) → (y = z)))
- module: `library/set/infinity.zp`
- canonical RPN: `((∀ ((∀ B) ((S ((B B) ((→ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) B) B) B) ((B (S ((→ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) B) B) B) = C) S) B) B) ∀)`
- steps: 358
- conservative axioms: `ax_B`, `ax_C`, `ax_S`, `ax_eq_refl`, `ax_eq_sym`, `ax_eq_trans`, `ax_ext`, `ax_forall_inst`
- independent clients: `examples/set/infinity_client.zp`, `examples/set/omega_client.zp`, `examples/set/omega_induction_client.zp`

### `set.infinity.inductive_has_empty` (`inductive_has_empty`, ZF)

- statement: ∀x. ((∃y. (∀x. ¬(x ∈ y) ∧ (y ∈ x)) ∧ ∀y. ((y ∈ x) → ∃z. ((z ∈ x) ∧ ∀x. ((x ∈ z) = ((x ∈ y) ∨ (x = y)))))) → ∃y. (∀x. ¬(x ∈ y) ∧ (y ∈ x)))
- module: `library/set/infinity.zp`
- canonical RPN: `(((→ ((∧ (∃ (((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (∈ C) B) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) C) B) S) B) S) B) (∃ (((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (∈ C) B) B) S) ∀)`
- steps: 358
- conservative axioms: `ax_B`, `ax_C`, `ax_S`, `ax_and_left`, `ax_eq_refl`, `ax_eq_sym`
- independent clients: `examples/set/infinity_client.zp`, `examples/set/omega_client.zp`, `examples/set/omega_induction_client.zp`

### `set.infinity` (`inductive_closed`, ZF)

- statement: ∀x. ∀y. ((∃y. (∀x. ¬(x ∈ y) ∧ (y ∈ x)) ∧ ∀y. ((y ∈ x) → ∃z. ((z ∈ x) ∧ ∀x. ((x ∈ z) = ((x ∈ y) ∨ (x = y)))))) → ((y ∈ x) → ∃z. ((z ∈ x) ∧ ∀x. ((x ∈ z) = ((x ∈ y) ∨ (x = y))))))
- module: `library/set/infinity.zp`
- canonical RPN: `((∀ ((B (→ ((∧ (∃ (((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (∈ C) B) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) C) B) S) B) S) B) B) ((S ((→ B) (∈ C) B) B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) C) B) S) S) B) ∀)`
- steps: 358
- conservative axioms: `ax_B`, `ax_C`, `ax_S`, `ax_and_right`, `ax_eq_refl`, `ax_eq_sym`, `ax_forall_inst`
- independent clients: `examples/set/infinity_client.zp`, `examples/set/omega_client.zp`, `examples/set/omega_induction_client.zp`

### `set.intersection` (`intersection_exists`, ZF)

- statement: ∀x. ∀y. ∃z. ∀w. ((w ∈ z) = ((w ∈ x) ∧ (w ∈ y)))
- module: `library/set/intersection.zp`
- canonical RPN: `((∀ ((∃ B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∧ B) (∈ C) B) B) B) ((B (∈ C) B) I C) C) B) B) B) B) ∀)`
- steps: 67
- conservative axioms: `ax_B`, `ax_C`, `ax_eq_refl`, `ax_eq_sym`, `ax_sep`
- independent clients: `examples/set/intersection_client.zp`

### `set.omega.omega_exists` (`omega_exists`, ZF)

- statement: ∀x. ((∃y. (∀x. ¬(x ∈ y) ∧ (y ∈ x)) ∧ ∀y. ((y ∈ x) → ∃z. ((z ∈ x) ∧ ∀x. ((x ∈ z) = ((x ∈ y) ∨ (x = y)))))) → ∃y. ∀z. ((z ∈ y) = ((z ∈ x) ∧ ∀x. ((∃y. (∀x. ¬(x ∈ y) ∧ (y ∈ x)) ∧ ∀y. ((y ∈ x) → ∃z. ((z ∈ x) ∧ ∀x. ((x ∈ z) = ((x ∈ y) ∨ (x = y)))))) → (z ∈ x)))))
- module: `library/set/omega.zp`
- canonical RPN: `(((→ ((∧ (∃ (((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (∈ C) B) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) C) B) S) B) S) B) (∃ ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∧ B) (∈ C) B) B) (∀ (((→ ((∧ (∃ (((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (∈ C) B) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) C) B) S) B) S) B) S) ∈ B) B) C) B) B) B) S) ∀)`
- steps: 3763
- conservative axioms: `ax_B`, `ax_C`, `ax_I`, `ax_S`, `ax_eq_refl`, `ax_eq_sym`, `ax_ex_intro`, `ax_forall_inst`, `ax_imp_1`, `ax_sep`
- independent clients: `examples/set/omega_client.zp`, `examples/set/omega_induction_client.zp`

### `set.omega.omega_minimal` (`omega_minimal`, ZF)

- statement: ∀x. ∀y. ((∃y. (∀x. ¬(x ∈ y) ∧ (y ∈ x)) ∧ ∀y. ((y ∈ x) → ∃z. ((z ∈ x) ∧ ∀x. ((x ∈ z) = ((x ∈ y) ∨ (x = y)))))) → (∀z. ((z ∈ y) = ((z ∈ x) ∧ ∀x. ((∃y. (∀x. ¬(x ∈ y) ∧ (y ∈ x)) ∧ ∀y. ((y ∈ x) → ∃z. ((z ∈ x) ∧ ∀x. ((x ∈ z) = ((x ∈ y) ∨ (x = y)))))) → (z ∈ x)))) → ∀x. ((∃y. (∀x. ¬(x ∈ y) ∧ (y ∈ x)) ∧ ∀y. ((y ∈ x) → ∃z. ((z ∈ x) ∧ ∀x. ((x ∈ z) = ((x ∈ y) ∨ (x = y)))))) → ∀z. ((z ∈ y) → (z ∈ x)))))
- module: `library/set/omega.zp`
- canonical RPN: `((∀ ((B (→ ((∧ (∃ (((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (∈ C) B) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) C) B) S) B) S) B) B) ((S ((→ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∧ B) (∈ C) B) B) (∀ (((→ ((∧ (∃ (((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (∈ C) B) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) C) B) S) B) S) B) S) ∈ B) B) C) B) B) B) B) (∀ (((→ ((∧ (∃ (((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (∈ C) B) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) C) B) S) B) S) B) S) ((∀ B) ((B (S ((→ B) (∈ C) B) B) B) (∈ C) C) B) B) B) C) S) B) ∀)`
- steps: 3763
- conservative axioms: `ax_B`, `ax_C`, `ax_S`, `ax_and_right`, `ax_eq_refl`, `ax_eq_sym`, `ax_forall_inst`, `ax_iff_left`, `ax_imp_1`
- independent clients: `examples/set/omega_client.zp`, `examples/set/omega_induction_client.zp`

### `set.omega.omega_inductive` (`omega_inductive`, ZF)

- statement: ∀x. ∀y. ((∃y. (∀x. ¬(x ∈ y) ∧ (y ∈ x)) ∧ ∀y. ((y ∈ x) → ∃z. ((z ∈ x) ∧ ∀x. ((x ∈ z) = ((x ∈ y) ∨ (x = y)))))) → (∀z. ((z ∈ y) = ((z ∈ x) ∧ ∀x. ((∃y. (∀x. ¬(x ∈ y) ∧ (y ∈ x)) ∧ ∀y. ((y ∈ x) → ∃z. ((z ∈ x) ∧ ∀x. ((x ∈ z) = ((x ∈ y) ∨ (x = y)))))) → (z ∈ x)))) → (∃x. (∀y. ¬(y ∈ x) ∧ (x ∈ y)) ∧ ∀x. ((x ∈ y) → ∃z. ((z ∈ y) ∧ ∀y. ((y ∈ z) = ((y ∈ x) ∨ (y = x))))))))
- module: `library/set/omega.zp`
- canonical RPN: `((∀ ((B (→ ((∧ (∃ (((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (∈ C) B) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) C) B) S) B) S) B) B) ((S ((→ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∧ B) (∈ C) B) B) (∀ (((→ ((∧ (∃ (((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (∈ C) B) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) C) B) S) B) S) B) S) ∈ B) B) C) B) B) B) B) ((∧ (∃ (((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (∈ C) B) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) C) B) S) B) S) C) S) B) ∀)`
- steps: 3763
- conservative axioms: `ax_B`, `ax_C`, `ax_S`, `ax_and_intro`, `ax_and_left`, `ax_and_right`, `ax_eq_refl`, `ax_eq_sym`, `ax_eq_trans`, `ax_ex_intro`, `ax_ext`, `ax_false_elim`, `ax_forall_inst`, `ax_iff_intro`, `ax_iff_left`, `ax_iff_right`
- independent clients: `examples/set/omega_client.zp`, `examples/set/omega_induction_client.zp`

### `set.omega.omega_unique` (`omega_unique`, ZF)

- statement: ∀x. ∀y. ∀z. ((∃y. (∀x. ¬(x ∈ y) ∧ (y ∈ x)) ∧ ∀y. ((y ∈ x) → ∃z. ((z ∈ x) ∧ ∀x. ((x ∈ z) = ((x ∈ y) ∨ (x = y)))))) → (∀z. ((z ∈ y) = ((z ∈ x) ∧ ∀x. ((∃y. (∀x. ¬(x ∈ y) ∧ (y ∈ x)) ∧ ∀y. ((y ∈ x) → ∃z. ((z ∈ x) ∧ ∀x. ((x ∈ z) = ((x ∈ y) ∨ (x = y)))))) → (z ∈ x)))) → (∀y. ((y ∈ z) = ((y ∈ x) ∧ ∀x. ((∃y. (∀x. ¬(x ∈ y) ∧ (y ∈ x)) ∧ ∀y. ((y ∈ x) → ∃z. ((z ∈ x) ∧ ∀x. ((x ∈ z) = ((x ∈ y) ∨ (x = y)))))) → (y ∈ x)))) → (y = z))))
- module: `library/set/omega.zp`
- canonical RPN: `((∀ ((∀ B) ((B (B (→ ((∧ (∃ (((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (∈ C) B) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) C) B) S) B) S) B) B) B) ((S ((B B) ((→ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∧ B) (∈ C) B) B) (∀ (((→ ((∧ (∃ (((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (∈ C) B) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) C) B) S) B) S) B) S) ∈ B) B) C) B) B) B) B) B) ((B (S ((→ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∧ B) (∈ C) B) B) (∀ (((→ ((∧ (∃ (((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (∈ C) B) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) C) B) S) B) S) B) S) ∈ B) B) C) B) B) B) B) B) = C) S) S) B) B) ∀)`
- steps: 3763
- conservative axioms: `ax_B`, `ax_C`, `ax_S`, `ax_and_intro`, `ax_and_left`, `ax_and_right`, `ax_eq_refl`, `ax_eq_sym`, `ax_eq_trans`, `ax_ex_intro`, `ax_ext`, `ax_false_elim`, `ax_forall_inst`, `ax_iff_intro`, `ax_iff_left`, `ax_iff_right`, `ax_imp_1`
- independent clients: `examples/set/omega_client.zp`, `examples/set/omega_induction_client.zp`

### `set.omega` (`omega_independent`, ZF)

- statement: ∀x. ∀y. ∀z. ∀w. ((∃y. (∀x. ¬(x ∈ y) ∧ (y ∈ x)) ∧ ∀y. ((y ∈ x) → ∃z. ((z ∈ x) ∧ ∀x. ((x ∈ z) = ((x ∈ y) ∨ (x = y)))))) → (∀y. ((y ∈ z) = ((y ∈ x) ∧ ∀x. ((∃y. (∀x. ¬(x ∈ y) ∧ (y ∈ x)) ∧ ∀y. ((y ∈ x) → ∃z. ((z ∈ x) ∧ ∀x. ((x ∈ z) = ((x ∈ y) ∨ (x = y)))))) → (y ∈ x)))) → ((∃x. (∀y. ¬(y ∈ x) ∧ (x ∈ y)) ∧ ∀x. ((x ∈ y) → ∃z. ((z ∈ y) ∧ ∀y. ((y ∈ z) = ((y ∈ x) ∨ (y = x)))))) → (∀x. ((x ∈ w) = ((x ∈ y) ∧ ∀y. ((∃x. (∀y. ¬(y ∈ x) ∧ (x ∈ y)) ∧ ∀x. ((x ∈ y) → ∃z. ((z ∈ y) ∧ ∀y. ((y ∈ z) = ((y ∈ x) ∨ (y = x)))))) → (x ∈ y)))) → (z = w)))))
- module: `library/set/omega.zp`
- canonical RPN: `((∀ ((∀ B) (((∀ B) B) ((B (B (B (→ ((∧ (∃ (((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (∈ C) B) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) C) B) S) B) S) B) B) B) B) ((B (S ((B B) ((→ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∧ B) (∈ C) B) B) (∀ (((→ ((∧ (∃ (((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (∈ C) B) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) C) B) S) B) S) B) S) ∈ B) B) C) B) B) B) B) B) B) ((B (B (→ ((∧ (∃ (((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (∈ C) B) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) C) B) S) B) S) B) B) B) ((B (S ((→ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∧ B) (∈ C) B) B) (∀ (((→ ((∧ (∃ (((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (∈ C) B) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) C) B) S) B) S) B) S) ∈ B) B) C) B) B) B) B) B) = C) S) C) S) B) B) B) ∀)`
- steps: 3763
- conservative axioms: `ax_B`, `ax_C`, `ax_S`, `ax_and_intro`, `ax_and_left`, `ax_and_right`, `ax_eq_refl`, `ax_eq_sym`, `ax_eq_trans`, `ax_ex_intro`, `ax_ext`, `ax_false_elim`, `ax_forall_inst`, `ax_iff_intro`, `ax_iff_left`, `ax_iff_right`, `ax_imp_1`
- independent clients: `examples/set/omega_client.zp`, `examples/set/omega_induction_client.zp`

### `set.omega_induction` (`omega_induction`, ZF)

- statement: ∀x. ∀y. ((∃y. (∀x. ¬(x ∈ y) ∧ (y ∈ x)) ∧ ∀y. ((y ∈ x) → ∃z. ((z ∈ x) ∧ ∀x. ((x ∈ z) = ((x ∈ y) ∨ (x = y)))))) → (∀z. ((z ∈ y) = ((z ∈ x) ∧ ∀x. ((∃y. (∀x. ¬(x ∈ y) ∧ (y ∈ x)) ∧ ∀y. ((y ∈ x) → ∃z. ((z ∈ x) ∧ ∀x. ((x ∈ z) = ((x ∈ y) ∨ (x = y)))))) → (z ∈ x)))) → ∀x. (∃y. (∀x. ¬(x ∈ y) ∧ (y ∈ x)) → (∀z. ((z ∈ y) → ((z ∈ x) → ∃w. ((w ∈ y) ∧ (∀x. ((x ∈ w) = ((x ∈ z) ∨ (x = z))) ∧ (w ∈ x))))) → ∀z. ((z ∈ y) → (z ∈ x))))))
- module: `library/set/omega_induction.zp`
- canonical RPN: `((∀ ((B (→ ((∧ (∃ (((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (∈ C) B) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) C) B) S) B) S) B) B) ((S ((→ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∧ B) (∈ C) B) B) (∀ (((→ ((∧ (∃ (((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (∈ C) B) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) C) B) S) B) S) B) S) ∈ B) B) C) B) B) B) B) (∀ (((→ (∃ (((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (∈ C) B) B) B) S) ((S ((→ B) ((∀ B) ((B (S ((→ B) (∈ C) B) B) B) (((S ((→ B) (∈ C) B) B) S) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((S ((∧ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) B) B) C) (∈ C) B) C) B) B) S) B) B) B) ((∀ B) ((B (S ((→ B) (∈ C) B) B) B) (∈ C) C) B) S) B) B) C) S) B) ∀)`
- steps: 5357
- conservative axioms: `ax_B`, `ax_C`, `ax_I`, `ax_S`, `ax_and_intro`, `ax_and_left`, `ax_and_right`, `ax_eq_refl`, `ax_eq_sym`, `ax_eq_trans`, `ax_ex_intro`, `ax_ext`, `ax_false_elim`, `ax_forall_inst`, `ax_iff_intro`, `ax_iff_left`, `ax_iff_right`, `ax_imp_1`, `ax_sep`
- independent clients: `examples/set/omega_induction_client.zp`

### `set.ordered_pair.kpair_exists` (`kpair_exists`, ZF)

- statement: ∀x. ∀y. ∃z. ∀w. ((w ∈ z) = (∀y. ((y ∈ w) = (y = x)) ∨ ∀z. ((z ∈ w) = ((z = x) ∨ (z = y)))))
- module: `library/set/ordered_pair.zp`
- canonical RPN: `((∀ ((∃ B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) S) B) B) B) B) ∀)`
- steps: 4051
- conservative axioms: `ax_B`, `ax_C`, `ax_I`, `ax_S`, `ax_eq_refl`, `ax_eq_sym`, `ax_eq_trans`, `ax_ex_intro`, `ax_ext`, `ax_forall_inst`, `ax_iff_intro`, `ax_iff_left`, `ax_iff_right`, `ax_or_elim`, `ax_or_intro_left`, `ax_or_intro_right`, `ax_pair`
- independent clients: `examples/set/cantor_client.zp`, `examples/set/cantor_zfc_client.zp`, `examples/set/cartesian_client.zp`, `examples/set/choice_client.zp`, `examples/set/choice_duplicate_fibers_client.zp`, `examples/set/choice_empty_index_client.zp`, `examples/set/ordered_pair_client.zp`, `examples/set/relation_client.zp`

### `set.ordered_pair` (`kpair_injective`, ZF)

- statement: ∀x. ∀y. ∀z. ∀w. ∀x0. (∀z. ((z ∈ x0) = (∀y. ((y ∈ z) = (y = x)) ∨ ∀w. ((w ∈ z) = ((w = x) ∨ (w = y))))) → (∀x. ((x ∈ x0) = (∀y. ((y ∈ x) = (y = z)) ∨ ∀y. ((y ∈ x) = ((y = z) ∨ (y = w))))) → ((x = z) ∧ (y = w))))
- module: `library/set/ordered_pair.zp`
- canonical RPN: `((∀ ((∀ B) (((∀ B) B) ((((∀ B) B) B) ((S ((B B) ((B B) ((S B) (((→ B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) S) B) B) B) B) B) B) B) ((((S ((C B) (((→ B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) S) B) B) B) B) B) S) B) ((B (C ((B B) ((∧ B) = B) B) B) B) = C) B) S) B) B) B) B) ∀)`
- steps: 4051
- conservative axioms: `ax_B`, `ax_C`, `ax_I`, `ax_S`, `ax_and_intro`, `ax_and_left`, `ax_and_right`, `ax_eq_refl`, `ax_eq_sym`, `ax_eq_trans`, `ax_ex_intro`, `ax_forall_inst`, `ax_iff_intro`, `ax_iff_left`, `ax_iff_right`, `ax_or_elim`, `ax_or_intro_left`, `ax_or_intro_right`, `ax_pair`
- independent clients: `examples/set/cantor_client.zp`, `examples/set/cantor_zfc_client.zp`, `examples/set/cartesian_client.zp`, `examples/set/choice_client.zp`, `examples/set/choice_duplicate_fibers_client.zp`, `examples/set/choice_empty_index_client.zp`, `examples/set/ordered_pair_client.zp`, `examples/set/relation_client.zp`

### `set.pair_exists_unique` (`pair_exists_unique`, ZF)

- statement: ∀x. ∃y. (∀z. ((z ∈ y) = ((z = x) ∨ (z = x))) ∧ ∀z. (∀y. ((y ∈ z) = ((y = x) ∨ (y = x))) → (z = y)))
- module: `library/set/pair_exists_unique.zp`
- canonical RPN: `((∃ ((S ((∧ B) ((((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) I S) B) B) ((∀ B) ((B (S ((→ B) ((((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) I S) B) B) B) (= C) C) B) S) B) ∀)`
- steps: 722
- conservative axioms: `ax_B`, `ax_C`, `ax_I`, `ax_S`, `ax_and_intro`, `ax_eq_refl`, `ax_eq_sym`, `ax_eq_trans`, `ax_ex_intro`, `ax_ext`, `ax_forall_inst`, `ax_pair`
- independent clients: `examples/set/replacement_client.zp`

### `set.pair_unique` (`pair_unique`, ZF)

- statement: ∀x. ∀y. ∀z. ∀w. (∀w. ((w ∈ z) = ((w = x) ∨ (w = y))) → (∀z. ((z ∈ w) = ((z = x) ∨ (z = y))) → (z = w)))
- module: `library/set/pair_unique.zp`
- canonical RPN: `((∀ ((∀ B) (((∀ B) B) ((S ((S B) (((B B) B) (((→ B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) B) B) B) B) ((C ((B B) ((S B) (((→ B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) B) B) B) B) = C) S) B) B) B) ∀)`
- steps: 244
- conservative axioms: `ax_B`, `ax_C`, `ax_S`, `ax_eq_refl`, `ax_eq_sym`, `ax_eq_trans`, `ax_ext`, `ax_forall_inst`
- independent clients: `examples/set/cantor_client.zp`, `examples/set/cantor_zfc_client.zp`, `examples/set/cartesian_client.zp`, `examples/set/choice_client.zp`, `examples/set/choice_duplicate_fibers_client.zp`, `examples/set/choice_empty_index_client.zp`, `examples/set/ordered_pair_client.zp`, `examples/set/pair_unique_client.zp`, `examples/set/relation_client.zp`, `examples/set/replacement_client.zp`

### `set.power.power_exists` (`power_exists`, ZF)

- statement: ∀x. ∃y. ∀z. ((z ∈ y) = ∀y. ((y ∈ z) → (y ∈ x)))
- module: `library/set/power.zp`
- canonical RPN: `((∃ ((∀ B) (((S ((= B) (∈ C) B) B) C) ((∀ B) (((S ((→ B) (∈ C) B) B) C) (∈ C) B) B) B) B) B) ∀)`
- steps: 154
- conservative axioms: `ax_B`, `ax_eq_refl`, `ax_eq_sym`, `ax_power`
- independent clients: `examples/set/cartesian_client.zp`, `examples/set/choice_client.zp`, `examples/set/choice_duplicate_fibers_client.zp`, `examples/set/choice_empty_index_client.zp`, `examples/set/power_client.zp`

### `set.power` (`power_self_mem`, ZF)

- statement: ∀x. ∀y. (∀z. ((z ∈ y) = ∀y. ((y ∈ z) → (y ∈ x))) → (x ∈ y))
- module: `library/set/power.zp`
- canonical RPN: `((∀ ((S ((→ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((∀ B) (((S ((→ B) (∈ C) B) B) C) (∈ C) B) B) B) B) B) B) ∈ S) B) ∀)`
- steps: 154
- conservative axioms: `ax_B`, `ax_C`, `ax_S`, `ax_eq_sym`, `ax_forall_inst`, `ax_iff_right`
- independent clients: `examples/set/cartesian_client.zp`, `examples/set/choice_client.zp`, `examples/set/choice_duplicate_fibers_client.zp`, `examples/set/choice_empty_index_client.zp`, `examples/set/power_client.zp`

### `set.relation.pairin_endpoints` (`pairin_endpoints`, ZF)

- statement: ∀x. ∀y. ∀z. ∀w. ∀x0. (∀w. ((w ∈ x) → ∃x. ((x ∈ y) ∧ ∃y. ((y ∈ z) ∧ ∀z. ((z ∈ w) = (∀y. ((y ∈ z) = (y = x)) ∨ ∀w. ((w ∈ z) = ((w = x) ∨ (w = y)))))))) → (∃y. ((y ∈ x) ∧ ∀x. ((x ∈ y) = (∀y. ((y ∈ x) = (y = w)) ∨ ∀y. ((y ∈ x) = ((y = w) ∨ (y = x0)))))) → ((w ∈ y) ∧ (x0 ∈ z))))
- module: `library/set/relation.zp`
- canonical RPN: `((∀ ((∀ B) (((∀ B) B) ((((∀ B) B) B) ((S ((S B) (((B B) B) (((B B) B) (((→ B) B) (((∀ B) B) ((B (B (S ((→ B) (∈ C) B) B) B) B) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∀ B) B) ((B (B (S ((= B) (∈ C) B) B) B) B) ((B (S ((∨ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) S) C) B) C) B) C) B) C) B) B) B) B) B) B) ((B (B (S ((S B) (((→ B) B) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) S) B) B) C) B) B) B) B) B) B) ((B (C ((B B) ((∧ B) (∈ C) B) B) B) B) (∈ C) C) C) S) B) B) B) B) ∀)`
- steps: 9127
- conservative axioms: `ax_B`, `ax_C`, `ax_I`, `ax_S`, `ax_and_intro`, `ax_and_left`, `ax_and_right`, `ax_eq_refl`, `ax_eq_sym`, `ax_eq_trans`, `ax_ex_intro`, `ax_forall_inst`, `ax_iff_intro`, `ax_iff_left`, `ax_iff_right`, `ax_or_elim`, `ax_or_intro_left`, `ax_or_intro_right`, `ax_pair`
- independent clients: `examples/set/cantor_client.zp`, `examples/set/cantor_zfc_client.zp`, `examples/set/relation_client.zp`

### `set.relation` (`function_value_unique`, ZF)

- statement: ∀x. ∀y. ∀z. ∀w. ∀x0. ∀x1. ((∀w. ((w ∈ x) → ∃x. ((x ∈ y) ∧ ∃y. ((y ∈ z) ∧ ∀z. ((z ∈ w) = (∀y. ((y ∈ z) = (y = x)) ∨ ∀w. ((w ∈ z) = ((w = x) ∨ (w = y)))))))) ∧ ∀w. ((w ∈ y) → ∃y. (((y ∈ z) ∧ ∃z. ((z ∈ x) ∧ ∀x. ((x ∈ z) = (∀y. ((y ∈ x) = (y = w)) ∨ ∀z. ((z ∈ x) = ((z = w) ∨ (z = y))))))) ∧ ∀x0. (((x0 ∈ z) ∧ ∃y. ((y ∈ x) ∧ ∀x. ((x ∈ y) = (∀y. ((y ∈ x) = (y = w)) ∨ ∀y. ((y ∈ x) = ((y = w) ∨ (y = x0))))))) → (x0 = y))))) → (∃y. ((y ∈ x) ∧ ∀x. ((x ∈ y) = (∀y. ((y ∈ x) = (y = w)) ∨ ∀y. ((y ∈ x) = ((y = w) ∨ (y = x0)))))) → (∃y. ((y ∈ x) ∧ ∀x. ((x ∈ y) = (∀y. ((y ∈ x) = (y = w)) ∨ ∀y. ((y ∈ x) = ((y = w) ∨ (y = x1)))))) → ((x0 ∈ z) → ((x1 ∈ z) → (x0 = x1))))))
- module: `library/set/relation.zp`
- canonical RPN: `((∀ ((∀ B) (((∀ B) B) ((((∀ B) B) B) (((((∀ B) B) B) B) ((C ((S B) (((B B) B) (((B B) B) (((B B) B) (((→ B) B) ((S ((S B) (((∧ B) B) (((∀ B) B) ((B (B (S ((→ B) (∈ C) B) B) B) B) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∀ B) B) ((B (B (S ((= B) (∈ C) B) B) B) B) ((B (S ((∨ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) S) C) B) C) B) C) B) C) B) B) B) B) (((∀ B) B) (((B (S ((→ B) (∈ C) B) B) B) C) (((∃ B) B) ((S ((S B) (((S B) B) ((((∧ B) B) B) (((B (S ((∧ B) (∈ C) B) B) B) C) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) S) B) B) C) B) B) B) B) B) B) ((((∀ B) B) B) ((C ((C B) (((B B) B) (((S B) B) ((((→ B) B) B) (((B (S ((∧ B) (∈ C) B) B) B) C) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) S) B) B) C) B) B) B) B) B) B) B) (= C) C) B) S) B) B) B) S) B) B) B) B) B) B) ((B (S ((S B) (((B B) B) (((→ B) B) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) S) B) B) C) B) B) B) B) B) B) ((B (C ((B B) ((S B) (((→ B) B) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) S) B) B) C) B) B) B) B) B) B) ((S ((B B) ((→ B) (∈ C) B) B) B) ((B (S ((→ B) (∈ C) B) B) B) = C) S) C) S) S) B) B) B) B) B) ∀)`
- steps: 9127
- conservative axioms: `ax_B`, `ax_C`, `ax_I`, `ax_S`, `ax_and_intro`, `ax_and_left`, `ax_and_right`, `ax_eq_refl`, `ax_eq_sym`, `ax_eq_trans`, `ax_ex_intro`, `ax_forall_inst`, `ax_iff_intro`, `ax_iff_left`, `ax_iff_right`, `ax_or_elim`, `ax_or_intro_left`, `ax_or_intro_right`, `ax_pair`
- independent clients: `examples/set/cantor_client.zp`, `examples/set/cantor_zfc_client.zp`, `examples/set/relation_client.zp`

### `set.replacement_singleton` (`singleton_image_exists`, ZF)

- statement: ∀x. ∃y. ∀z. ((z ∈ y) = ∃y. ((y ∈ x) ∧ ∀x. ((x ∈ z) = ((x = y) ∨ (x = y)))))
- module: `library/set/replacement_singleton.zp`
- canonical RPN: `((∃ ((∀ B) (((S ((= B) (∈ C) B) B) C) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ((((((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) B) I S) I B) C) C) B) B) B) B) ∀)`
- steps: 1290
- conservative axioms: `ax_B`, `ax_C`, `ax_I`, `ax_S`, `ax_and_intro`, `ax_and_left`, `ax_and_right`, `ax_eq_refl`, `ax_eq_sym`, `ax_eq_trans`, `ax_ex_intro`, `ax_ext`, `ax_forall_inst`, `ax_imp_1`, `ax_pair`, `ax_repl`
- independent clients: `examples/set/replacement_client.zp`

### `set.russell` (`no_universal_set`, ZF)

- statement: ∀x. ¬∀y. (y ∈ x)
- module: `library/set/russell.zp`
- canonical RPN: `(((→ (∀ (∈ C) B) B) False C) ∀)`
- steps: 107
- conservative axioms: `ax_B`, `ax_C`, `ax_I`, `ax_S`, `ax_and_intro`, `ax_and_right`, `ax_eq_refl`, `ax_eq_sym`, `ax_forall_inst`, `ax_iff_left`, `ax_iff_right`, `ax_sep`
- independent clients: `examples/set/russell_client.zp`

### `set.singleton_exists` (`singleton_exists`, ZF)

- statement: ∀x. ∃y. ∀z. ((z ∈ y) = (z = x))
- module: `library/set/singleton_exists.zp`
- canonical RPN: `((∃ ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) ∀)`
- steps: 112
- conservative axioms: `ax_B`, `ax_C`, `ax_S`, `ax_eq_refl`, `ax_eq_sym`, `ax_eq_trans`, `ax_ex_intro`, `ax_forall_inst`, `ax_iff_intro`, `ax_or_elim`, `ax_or_intro_left`, `ax_pair`
- independent clients: `examples/set/cantor_client.zp`, `examples/set/cantor_zfc_client.zp`, `examples/set/cartesian_client.zp`, `examples/set/choice_client.zp`, `examples/set/choice_duplicate_fibers_client.zp`, `examples/set/choice_empty_index_client.zp`, `examples/set/foundation_client.zp`, `examples/set/ordered_pair_client.zp`, `examples/set/relation_client.zp`, `examples/set/singleton_exists_client.zp`

### `set.singleton_unique` (`singleton_unique`, ZF)

- statement: ∀x. ∀y. ∀z. (∀z. ((z ∈ y) = (z = x)) → (∀y. ((y ∈ z) = (y = x)) → (y = z)))
- module: `library/set/singleton_unique.zp`
- canonical RPN: `((∀ ((∀ B) ((S ((B B) ((→ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) ((B (S ((→ B) ((∀ B) (((S ((= B) (∈ C) B) B) C) (= C) B) B) B) B) B) = C) S) B) B) ∀)`
- steps: 153
- conservative axioms: `ax_B`, `ax_C`, `ax_S`, `ax_eq_refl`, `ax_eq_sym`, `ax_eq_trans`, `ax_ext`, `ax_forall_inst`
- independent clients: `examples/set/cantor_client.zp`, `examples/set/cantor_zfc_client.zp`, `examples/set/cartesian_client.zp`, `examples/set/choice_client.zp`, `examples/set/choice_duplicate_fibers_client.zp`, `examples/set/choice_empty_index_client.zp`, `examples/set/ordered_pair_client.zp`, `examples/set/relation_client.zp`, `examples/set/singleton_unique_client.zp`

### `set.subset_antisym` (`subset_antisym`, ZF)

- statement: ∀x. ∀y. (∀z. ((z ∈ x) → (z ∈ y)) → (∀z. ((z ∈ y) → (z ∈ x)) → (x = y)))
- module: `library/set/subset_antisym.zp`
- canonical RPN: `((∀ ((S ((→ B) ((∀ B) ((B (S ((→ B) (∈ C) B) B) B) (∈ C) C) B) B) B) ((S ((→ B) (((∀ B) ((B (S ((→ B) (∈ C) B) B) B) (∈ C) C) B) C) B) B) = S) S) B) ∀)`
- steps: 142
- conservative axioms: `ax_B`, `ax_C`, `ax_S`, `ax_eq_refl`, `ax_eq_sym`, `ax_ext`, `ax_forall_inst`, `ax_iff_intro`
- independent clients: `examples/set/omega_client.zp`, `examples/set/omega_induction_client.zp`, `examples/set/subset_client.zp`

### `set.union.union_exists` (`union_exists`, ZF)

- statement: ∀x. ∃y. ∀z. ((z ∈ y) = ∃y. ((y ∈ x) ∧ (z ∈ y)))
- module: `library/set/union.zp`
- canonical RPN: `((∃ ((∀ B) (((S ((= B) (∈ C) B) B) C) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ∈ C) B) B) B) B) ∀)`
- steps: 479
- conservative axioms: `ax_B`, `ax_C`, `ax_eq_refl`, `ax_eq_sym`, `ax_union`
- independent clients: `examples/set/cartesian_client.zp`, `examples/set/choice_client.zp`, `examples/set/choice_duplicate_fibers_client.zp`, `examples/set/choice_empty_index_client.zp`, `examples/set/union_client.zp`

### `set.union` (`binary_union_exists`, ZF)

- statement: ∀x. ∀y. ∃z. ∀w. ((w ∈ z) = ((w ∈ x) ∨ (w ∈ y)))
- module: `library/set/union.zp`
- canonical RPN: `((∀ ((∃ B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (∈ C) B) B) B) (∈ C) C) B) B) B) B) ∀)`
- steps: 479
- conservative axioms: `ax_B`, `ax_C`, `ax_S`, `ax_and_intro`, `ax_and_left`, `ax_and_right`, `ax_eq_refl`, `ax_eq_sym`, `ax_eq_trans`, `ax_ex_intro`, `ax_forall_inst`, `ax_iff_intro`, `ax_iff_left`, `ax_iff_right`, `ax_or_elim`, `ax_or_intro_left`, `ax_or_intro_right`, `ax_pair`, `ax_union`
- independent clients: `examples/set/cartesian_client.zp`, `examples/set/choice_client.zp`, `examples/set/choice_duplicate_fibers_client.zp`, `examples/set/choice_empty_index_client.zp`, `examples/set/union_client.zp`

## library/set/logic

### `set.logic.or_idem` (`or_idem`, ZF)

- statement: ((P ∨ P) = P)
- module: `library/set/logic/or_idem.zp`
- canonical RPN: `((P P ∨) P =)`
- steps: 12
- conservative axioms: `ax_iff_intro`, `ax_or_elim`, `ax_or_intro_left`
- independent clients: `examples/set/cantor_client.zp`, `examples/set/cantor_zfc_client.zp`, `examples/set/cartesian_client.zp`, `examples/set/choice_client.zp`, `examples/set/choice_duplicate_fibers_client.zp`, `examples/set/choice_empty_index_client.zp`, `examples/set/foundation_client.zp`, `examples/set/ordered_pair_client.zp`, `examples/set/relation_client.zp`, `examples/set/singleton_exists_client.zp`
