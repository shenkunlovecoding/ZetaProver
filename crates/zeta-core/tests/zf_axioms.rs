//! Trusted-kernel contract for Z3 fixed-template ZF axioms.
//!
//! These tests pin the exact RPN shapes of the union, power-set, infinity, and
//! foundation templates, check that conclusions use the original parameters
//! and contain only I/K/B/C/S combinators (no Φ), verify PA rejection happens
//! before sort inference, and exercise transactional rollback on unsorted
//! arguments.

use std::collections::BTreeSet;

use zeta_core::{ErrorKind, Kernel, TermId, Theory};

const IND_TEMPLATE: &str = "((∧ (∃ (((∧ (∀ ((C ((→ B) (∈ C) B) B) False C) B) B) S) (∈ C) B) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ((∀ B) (((S ((= B) (∈ C) B) B) C) ((S ((∨ B) (∈ C) B) B) (= C) S) B) B) C) B) S) B) S)";

fn union_conclusion(an: &str) -> String {
    format!(
        "(((∀ B) (((S ((= B) (∈ C) B) B) C) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) ∈ C) B) B) {an} B) ∃)"
    )
}

fn power_conclusion(an: &str) -> String {
    format!(
        "(((∀ B) (((S ((= B) (∈ C) B) B) C) ((∀ B) (((S ((→ B) (∈ C) B) B) C) (∈ C) B) B) B) {an} B) ∃)"
    )
}

fn foundation_conclusion(an: &str) -> String {
    format!(
        "((∃ (∈ C) {an} B) (∃ ((S ((∧ B) (∈ C) B) B) ((C ((→ B) ((∃ B) (((S ((∧ B) (∈ C) B) B) C) (∈ C) B) B) B) B) False C) S) {an} B) →)"
    )
}

fn infinity_conclusion() -> String {
    format!("({IND_TEMPLATE} ∃)")
}

fn collect_atom_names(k: &Kernel, term: TermId, out: &mut BTreeSet<String>) {
    if let Some(atom) = k.as_atom(term) {
        out.insert(k.atom_name(atom).to_owned());
        return;
    }
    let (head, args) = k.as_app(term).expect("term is an atom or application");
    out.insert(k.atom_name(head).to_owned());
    for arg in args {
        collect_atom_names(k, *arg, out);
    }
}

/// Asserts that every atom in the conclusion is either the original parameter,
/// one of the set-theory/logical constants, or an I/K/B/C/S combinator, and
/// that the canonical RPN never mentions Φ.
fn assert_ikbcs_template_only(k: &Kernel, term: TermId, parameter: Option<&str>) {
    let mut atoms = BTreeSet::new();
    collect_atom_names(k, term, &mut atoms);
    for name in atoms {
        if parameter == Some(name.as_str()) {
            continue;
        }
        if matches!(
            name.as_str(),
            "∀" | "∃" | "∈" | "∧" | "∨" | "→" | "=" | "False"
        ) {
            continue;
        }
        assert!(
            matches!(name.as_str(), "I" | "K" | "B" | "C" | "S"),
            "unexpected atom `{name}` in a fixed Z3 template"
        );
    }
    let rpn = k.rpn(term);
    assert!(!rpn.contains('Φ'), "template must not use Φ: {rpn}");
    assert!(
        !rpn.contains('λ'),
        "template must not contain a binder: {rpn}"
    );
}

fn assert_exact_exists_template(k: &Kernel, thm: &zeta_core::Thm, expected: &str, a: TermId) {
    assert!(thm.is_closed());
    assert!(k.hypotheses(thm).expect("same kernel").is_empty());
    let prop = thm.prop();
    assert_eq!(k.rpn(prop), expected);
    let c = k.consts();
    let (head, args) = k.as_app(prop).expect("exists application");
    assert_eq!(head, k.as_atom(c.exists).unwrap());
    assert_eq!(args.len(), 1);
    let (pred_head, pred_args) = k.as_app(args[0]).expect("template application");
    assert_eq!(pred_head, k.as_atom(c.comb_b).unwrap());
    assert_eq!(pred_args.len(), 3);
    assert_eq!(*pred_args.last().unwrap(), a);
}

#[test]
fn union_and_power_have_exact_rpns_shapes_and_determinism() {
    for theory in [Theory::Zf, Theory::Zfc] {
        let mut k = Kernel::with_theory(theory);
        let a = k.fresh_atom("a");
        let an = k.rpn(a);

        let union = k.ax_union(a).expect("ax_union");
        let expected_union = union_conclusion(&an);
        assert_exact_exists_template(&k, &union, &expected_union, a);
        assert_eq!(k.ax_union(a).unwrap().prop(), union.prop());
        assert_eq!(k.ax_union(a).unwrap().prop(), union.prop());
        assert_ikbcs_template_only(&k, union.prop(), Some(&an));

        let power = k.ax_power(a).expect("ax_power");
        let expected_power = power_conclusion(&an);
        assert_exact_exists_template(&k, &power, &expected_power, a);
        assert_eq!(k.ax_power(a).unwrap().prop(), power.prop());
        assert_eq!(k.ax_power(a).unwrap().prop(), power.prop());
        assert_ikbcs_template_only(&k, power.prop(), Some(&an));

        // The two conclusions use the original parameter a verbatim.
        assert!(k.rpn(union.prop()).contains(&an));
        assert!(k.rpn(power.prop()).contains(&an));
    }
}

#[test]
fn foundation_has_top_level_implication_and_preserves_a() {
    for theory in [Theory::Zf, Theory::Zfc] {
        let mut k = Kernel::with_theory(theory);
        let c = k.consts();
        let a = k.fresh_atom("a");
        let an = k.rpn(a);

        let thm = k.ax_foundation(a).expect("ax_foundation");
        assert!(thm.is_closed());
        assert!(k.hypotheses(&thm).expect("same kernel").is_empty());
        let prop = thm.prop();
        let expected = foundation_conclusion(&an);
        assert_eq!(k.rpn(prop), expected);

        let (head, args) = k.as_app(prop).expect("implication application");
        assert_eq!(head, k.as_atom(c.imp).unwrap());
        assert_eq!(args.len(), 2);
        for side in args {
            let (side_head, side_args) = k.as_app(*side).expect("template application");
            assert_eq!(side_head, k.as_atom(c.comb_b).unwrap());
            assert_eq!(side_args.len(), 3);
            assert_eq!(*side_args.last().unwrap(), a);
        }
        assert_ikbcs_template_only(&k, prop, Some(&an));
        assert_eq!(k.ax_foundation(a).unwrap().prop(), prop);
        assert_eq!(k.ax_foundation(a).unwrap().prop(), prop);
    }
}

#[test]
fn infinity_is_a_closed_prop_with_exact_rpn() {
    for theory in [Theory::Zf, Theory::Zfc] {
        let mut k = Kernel::with_theory(theory);
        let c = k.consts();
        let thm = k.ax_infinity().expect("ax_infinity");
        assert!(thm.is_closed());
        assert!(k.hypotheses(&thm).expect("same kernel").is_empty());
        let prop = thm.prop();
        let expected = infinity_conclusion();
        assert_eq!(k.rpn(prop), expected);

        let (head, args) = k.as_app(prop).expect("exists application");
        assert_eq!(head, k.as_atom(c.exists).unwrap());
        assert_eq!(args.len(), 1);
        let (pred_head, _) = k.as_app(args[0]).expect("Ind template application");
        assert_eq!(pred_head, k.as_atom(c.comb_s).unwrap());
        assert_ikbcs_template_only(&k, prop, None);
        assert_eq!(k.ax_infinity().unwrap().prop(), prop);
        assert_eq!(k.ax_infinity().unwrap().prop(), prop);
    }
}

#[test]
fn all_z3_templates_are_ikbcs_only_without_phi() {
    for theory in [Theory::Zf, Theory::Zfc] {
        let mut k = Kernel::with_theory(theory);
        let a = k.fresh_atom("a");
        let an = k.rpn(a);
        let union = k.ax_union(a).unwrap();
        let power = k.ax_power(a).unwrap();
        let infinity = k.ax_infinity().unwrap();
        let foundation = k.ax_foundation(a).unwrap();
        for prop in [
            union.prop(),
            power.prop(),
            infinity.prop(),
            foundation.prop(),
        ] {
            let parameter = if prop == infinity.prop() {
                None
            } else {
                Some(an.as_str())
            };
            assert_ikbcs_template_only(&k, prop, parameter);
            let rpn = k.rpn(prop);
            assert!(!rpn.contains("natp"));
            assert!(!rpn.contains('0'));
            assert!(!rpn.contains('+'));
            assert!(!rpn.contains('*'));
        }
        // No temporary bound atom leaks into any conclusion: every non-builtin
        // atom in the union/power/foundation conclusions is exactly a, and the
        // infinity conclusion has no non-builtin atom at all.
        for prop in [union.prop(), power.prop(), foundation.prop()] {
            let mut atoms = BTreeSet::new();
            collect_atom_names(&k, prop, &mut atoms);
            assert_eq!(atoms.get(&an).map(String::as_str), Some(an.as_str()));
        }
    }
}

#[test]
fn set_axioms_are_rejected_in_pa_before_sort_inference() {
    let mut k = Kernel::new();
    assert_eq!(k.theory(), Theory::Pa);
    let c = k.consts();

    let a = k.fresh_atom("a");
    let err = k.ax_union(a).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::IllSorted);
    assert!(err.detail().contains("ax_union"));
    assert!(err.detail().contains("theory pa"));
    k.ensure_prop(a).expect("failed PA ax_union must not pin a");

    let b = k.fresh_atom("b");
    let err = k.ax_power(b).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::IllSorted);
    assert!(err.detail().contains("ax_power"));
    assert!(err.detail().contains("theory pa"));
    k.ensure_prop(b).expect("failed PA ax_power must not pin b");

    let d = k.fresh_atom("d");
    let err = k.ax_foundation(d).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::IllSorted);
    assert!(err.detail().contains("ax_foundation"));
    assert!(err.detail().contains("theory pa"));
    k.ensure_prop(d)
        .expect("failed PA ax_foundation must not pin d");

    let err = k.ax_infinity().unwrap_err();
    assert_eq!(err.kind(), ErrorKind::IllSorted);
    assert!(err.detail().contains("ax_infinity"));
    assert!(err.detail().contains("theory pa"));

    // The theory rejection runs before sort inference: even an ill-sorted
    // argument reports the PA rejection and its atoms stay unpinned.
    let e = k.fresh_atom("e");
    let bad = k.app(c.mem, &[e, c.falsity]);
    let err = k.ax_union(bad).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::IllSorted);
    assert!(err.detail().contains("ax_union"));
    assert!(err.detail().contains("theory pa"));
    assert!(!err.detail().contains("ill-sorted proposition"));
    k.ensure_prop(e).expect("failed PA call must not pin e");
    assert_eq!(k.theory(), Theory::Pa);
}

#[test]
fn invalid_sort_arguments_reject_with_rollback() {
    for theory in [Theory::Zf, Theory::Zfc] {
        let mut k = Kernel::with_theory(theory);
        let c = k.consts();
        let formula = k.app(c.eq, &[c.falsity, c.falsity]);

        // A Prop formula is not a Set argument.
        assert_eq!(
            k.ax_union(formula).unwrap_err().kind(),
            ErrorKind::IllSorted
        );
        assert_eq!(
            k.ax_power(formula).unwrap_err().kind(),
            ErrorKind::IllSorted
        );
        assert_eq!(
            k.ax_foundation(formula).unwrap_err().kind(),
            ErrorKind::IllSorted
        );
        // A relation constant is not a Set argument either.
        assert_eq!(k.ax_union(c.mem).unwrap_err().kind(), ErrorKind::IllSorted);
        assert_eq!(k.ax_power(c.mem).unwrap_err().kind(), ErrorKind::IllSorted);
        assert_eq!(
            k.ax_foundation(c.mem).unwrap_err().kind(),
            ErrorKind::IllSorted
        );

        // A partially inferred argument pins a fresh atom to Set before hitting
        // the mismatched component; the failed call must roll that back.
        let b = k.fresh_atom("b");
        let bad_b = k.app(c.mem, &[b, c.falsity]);
        assert_eq!(k.ax_union(bad_b).unwrap_err().kind(), ErrorKind::IllSorted);
        k.ensure_prop(b)
            .expect("failed ax_union must roll back b's inferred Set sort");

        let d = k.fresh_atom("d");
        let bad_d = k.app(c.mem, &[d, c.falsity]);
        assert_eq!(k.ax_power(bad_d).unwrap_err().kind(), ErrorKind::IllSorted);
        k.ensure_prop(d)
            .expect("failed ax_power must roll back d's inferred Set sort");

        let e = k.fresh_atom("e");
        let bad_e = k.app(c.mem, &[e, c.falsity]);
        assert_eq!(
            k.ax_foundation(bad_e).unwrap_err().kind(),
            ErrorKind::IllSorted
        );
        k.ensure_prop(e)
            .expect("failed ax_foundation must roll back e's inferred Set sort");

        // A failed check must not disturb an already-valid Set parameter.
        let x = k.fresh_atom("x");
        k.ax_union(x).expect("valid union pins x to Set");
        assert_eq!(
            k.ax_union(formula).unwrap_err().kind(),
            ErrorKind::IllSorted
        );
        k.ax_union(x)
            .expect("existing valid Set parameter survives a failed call");
    }
}

#[test]
fn repeated_calls_are_deterministic_across_zf_and_zfc() {
    for theory in [Theory::Zf, Theory::Zfc] {
        let mut k = Kernel::with_theory(theory);
        let a = k.fresh_atom("a");
        let u1 = k.ax_union(a).unwrap();
        let p1 = k.ax_power(a).unwrap();
        let i1 = k.ax_infinity().unwrap();
        let f1 = k.ax_foundation(a).unwrap();
        let u2 = k.ax_union(a).unwrap();
        let p2 = k.ax_power(a).unwrap();
        let i2 = k.ax_infinity().unwrap();
        let f2 = k.ax_foundation(a).unwrap();
        assert_eq!(u1.prop(), u2.prop());
        assert_eq!(p1.prop(), p2.prop());
        assert_eq!(i1.prop(), i2.prop());
        assert_eq!(f1.prop(), f2.prop());

        // Fresh kernels produce the same canonical RPNs in either theory.
        let mut other = Kernel::with_theory(theory);
        let other_a = other.fresh_atom("a");
        let other_union = other.ax_union(other_a).unwrap();
        let other_power = other.ax_power(other_a).unwrap();
        let other_infinity = other.ax_infinity().unwrap();
        let other_foundation = other.ax_foundation(other_a).unwrap();
        assert_eq!(other.rpn(other_union.prop()), k.rpn(u1.prop()));
        assert_eq!(other.rpn(other_power.prop()), k.rpn(p1.prop()));
        assert_eq!(other.rpn(other_infinity.prop()), k.rpn(i1.prop()));
        assert_eq!(other.rpn(other_foundation.prop()), k.rpn(f1.prop()));
    }
}
