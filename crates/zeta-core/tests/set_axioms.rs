//! Trusted-kernel contract for the Z1 set-theory axioms.
//!
//! `ax_ext`, `ax_empty` and `ax_pair` accept only their set parameters and
//! build the conclusion from fixed I/K/B/C/S templates.  These tests check the
//! exact RPN shapes, that the templates agree with the natural λ definitions
//! under the kernel's combinator equations, parameter order, and theory/sort
//! rejection with rollback.

use zeta_core::{ErrorKind, Kernel, TermId, Theory, Thm};

fn pin_function(k: &mut Kernel, x: TermId) {
    let arg = k.fresh_atom("arg");
    let applied = k.app(x, &[arg]);
    k.ax_eq_refl(applied).expect("pin x as a function");
    assert!(k.term_is_function(x));
}

fn forall_predicate(k: &Kernel, prop: TermId) -> TermId {
    let (head, args) = k.as_app(prop).expect("forall is an application");
    assert_eq!(k.atom_name(head), "∀");
    assert_eq!(args.len(), 1, "forall takes one predicate");
    args[0]
}

fn exists_predicate(k: &Kernel, prop: TermId) -> TermId {
    let (head, args) = k.as_app(prop).expect("exists is an application");
    assert_eq!(k.atom_name(head), "∃");
    assert_eq!(args.len(), 1, "exists takes one predicate");
    args[0]
}

fn implication_parts(k: &Kernel, prop: TermId) -> (TermId, TermId) {
    let (head, args) = k.as_app(prop).expect("implication is an application");
    assert_eq!(k.atom_name(head), "→");
    assert_eq!(args.len(), 2, "implication takes two arguments");
    (args[0], args[1])
}

fn equation_parts(k: &Kernel, prop: TermId) -> (TermId, TermId) {
    let (head, args) = k.as_app(prop).expect("equality is an application");
    assert_eq!(k.atom_name(head), "=");
    assert_eq!(args.len(), 2, "equality takes two arguments");
    (args[0], args[1])
}

/// Builds the equational theorem for one combinator redex rooted at `term`,
/// extending the primitive axiom equation with `congr` when the spine has
/// extra arguments.
fn redex_equation(k: &mut Kernel, term: TermId) -> Option<Thm> {
    let c = k.consts();
    let atom = |k: &Kernel, t: TermId| k.as_atom(t).expect("constant is atomic");
    let i = atom(k, c.comb_i);
    let kk = atom(k, c.comb_k);
    let b = atom(k, c.comb_b);
    let cc = atom(k, c.comb_c);
    let s = atom(k, c.comb_s);

    let (head, args) = k.as_app(term)?;
    let args = args.to_vec();
    let (mut eq, extras) = if head == i && !args.is_empty() {
        (k.ax_i(args[0]).expect("I reduction"), &args[1..])
    } else if head == kk && args.len() >= 2 {
        (k.ax_k(args[0], args[1]).expect("K reduction"), &args[2..])
    } else if head == b && args.len() >= 3 {
        (
            k.ax_b(args[0], args[1], args[2]).expect("B reduction"),
            &args[3..],
        )
    } else if head == cc && args.len() >= 3 {
        (
            k.ax_c(args[0], args[1], args[2]).expect("C reduction"),
            &args[3..],
        )
    } else if head == s && args.len() >= 3 {
        (
            k.ax_s(args[0], args[1], args[2]).expect("S reduction"),
            &args[3..],
        )
    } else {
        return None;
    };
    for &extra in extras {
        eq = k.congr(&eq, extra).expect("congr redex spine");
    }
    Some(eq)
}

fn find_redex(k: &mut Kernel, term: TermId, path: &mut Vec<u32>) -> Option<(Thm, Vec<u32>)> {
    if let Some(eq) = redex_equation(k, term) {
        return Some((eq, path.clone()));
    }
    let args = k.as_app(term).map(|(_, args)| args.to_vec());
    if let Some(args) = args {
        for (index, arg) in args.into_iter().enumerate() {
            path.push(index as u32);
            if let Some(found) = find_redex(k, arg, path) {
                return Some(found);
            }
            path.pop();
        }
    }
    None
}

/// Normalizes a theorem's proposition using only kernel combinator axioms via
/// `rewrite_at` until no I/K/B/C/S redex remains.
fn normalize_theorem(k: &mut Kernel, mut thm: Thm) -> Thm {
    for _ in 0..10_000 {
        let prop = thm.prop();
        let Some((eq, path)) = find_redex(k, prop, &mut Vec::new()) else {
            return thm;
        };
        thm = k
            .rewrite_at(&eq, &thm, &path)
            .expect("rewrite redex at path");
    }
    panic!("combinator normalization did not terminate");
}

/// Normalizes an arbitrary well-sorted term by normalizing its reflexivity
/// equation and reading the common normal form back out.
fn normalize_term(k: &mut Kernel, term: TermId) -> TermId {
    let refl = k.ax_eq_refl(term).expect("reflexivity sorts");
    let normalized = normalize_theorem(k, refl);
    let (lhs, rhs) = equation_parts(k, normalized.prop());
    assert_eq!(lhs, rhs, "both sides normalize identically");
    lhs
}

#[test]
fn set_axioms_have_exact_fixed_template_rpns() {
    for theory in [Theory::Zf, Theory::Zfc] {
        // Extensionality.
        let mut k = Kernel::with_theory(theory);
        let a = k.fresh_atom("a");
        let b = k.fresh_atom("b");
        let thm = k.ax_ext(a, b).expect("ax_ext");
        assert!(thm.is_closed());
        let (an, bn) = (k.rpn(a), k.rpn(b));
        let ext_applied = format!("((∀ B) ((B (S ((= B) (∈ C) B) B) B) (∈ C) C) {an} {bn} B)");
        let expected = format!("({ext_applied} ({an} {bn} =) →)");
        assert_eq!(k.rpn(thm.prop()), expected, "ax_ext({an},{bn}) shape");
        let c = k.consts();
        let (_, consequence) = implication_parts(&k, thm.prop());
        assert_eq!(consequence, k.app(c.eq, &[a, b]));
        // Deterministic hash-consing across repeated calls.
        assert_eq!(k.ax_ext(a, b).unwrap().prop(), thm.prop());

        // Empty set existence.
        let mut k = Kernel::with_theory(theory);
        let thm = k.ax_empty().expect("ax_empty");
        assert!(thm.is_closed());
        assert_eq!(
            k.rpn(thm.prop()),
            "((∀ ((C ((→ B) (∈ C) B) B) False C) B) ∃)"
        );
        assert_eq!(k.ax_empty().unwrap().prop(), thm.prop());

        // Pairing.
        let mut k = Kernel::with_theory(theory);
        let a = k.fresh_atom("a");
        let b = k.fresh_atom("b");
        let thm = k.ax_pair(a, b).expect("ax_pair");
        assert!(thm.is_closed());
        let (an, bn) = (k.rpn(a), k.rpn(b));
        let pair_applied = format!(
            "(((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∨ B) (= C) B) B) B) (= C) C) B) {an} {bn} B)"
        );
        let expected = format!("({pair_applied} ∃)");
        assert_eq!(k.rpn(thm.prop()), expected, "ax_pair({an},{bn}) shape");
        assert_eq!(k.ax_pair(a, b).unwrap().prop(), thm.prop());
    }
}

#[test]
fn ext_template_unfolds_to_membership_equivalence() {
    for theory in [Theory::Zf, Theory::Zfc] {
        let mut k = Kernel::with_theory(theory);
        let c = k.consts();
        let a = k.fresh_atom("a");
        let b = k.fresh_atom("b");
        let ax = k.ax_ext(a, b).expect("ax_ext");
        let normalized = normalize_theorem(&mut k, ax);
        let (antecedent, consequence) = implication_parts(&k, normalized.prop());
        assert_eq!(consequence, k.app(c.eq, &[a, b]));
        let pred = forall_predicate(&k, antecedent);
        assert!(k.term_is_function(pred));

        let x = k.fresh_atom("x");
        let pred_x = k.app(pred, &[x]);
        let body = normalize_term(&mut k, pred_x);
        let mem_xa = k.app(c.mem, &[x, a]);
        let mem_xb = k.app(c.mem, &[x, b]);
        let expected = k.app(c.eq, &[mem_xa, mem_xb]);
        assert_eq!(body, expected, "Ext a b at fresh x");
        assert_ne!(mem_xa, mem_xb, "test parameters must differ");

        // Swapping the parameters swaps the two membership sides.
        let swapped = k.ax_ext(b, a).expect("ax_ext(b,a)");
        let swapped_norm = normalize_theorem(&mut k, swapped);
        let (swapped_antecedent, _) = implication_parts(&k, swapped_norm.prop());
        let swapped_pred = forall_predicate(&k, swapped_antecedent);
        let swapped_pred_x = k.app(swapped_pred, &[x]);
        let swapped_body = normalize_term(&mut k, swapped_pred_x);
        let swapped_expected = k.app(c.eq, &[mem_xb, mem_xa]);
        assert_eq!(swapped_body, swapped_expected, "Ext b a at fresh x");
        assert_ne!(body, swapped_body, "parameter order is visible");
    }
}

#[test]
fn empty_template_unfolds_to_membership_implication_falsity() {
    for theory in [Theory::Zf, Theory::Zfc] {
        let mut k = Kernel::with_theory(theory);
        let c = k.consts();
        let ax = k.ax_empty().expect("ax_empty");
        let normalized = normalize_theorem(&mut k, ax);
        let pred = exists_predicate(&k, normalized.prop());
        assert!(k.term_is_function(pred));

        let e = k.fresh_atom("e");
        let pred_e = k.app(pred, &[e]);
        let empty_e = normalize_term(&mut k, pred_e);
        let inner = forall_predicate(&k, empty_e);

        let x = k.fresh_atom("x");
        let inner_x = k.app(inner, &[x]);
        let body = normalize_term(&mut k, inner_x);
        let mem_xe = k.app(c.mem, &[x, e]);
        let expected = k.app(c.imp, &[mem_xe, c.falsity]);
        assert_eq!(body, expected, "Empty e at fresh x");
    }
}

#[test]
fn pair_template_unfolds_to_membership_equivalence_disjunction() {
    for theory in [Theory::Zf, Theory::Zfc] {
        let mut k = Kernel::with_theory(theory);
        let c = k.consts();
        let a = k.fresh_atom("a");
        let b = k.fresh_atom("b");
        let ax = k.ax_pair(a, b).expect("ax_pair");
        let normalized = normalize_theorem(&mut k, ax);
        let pair_pred = exists_predicate(&k, normalized.prop());
        assert!(k.term_is_function(pair_pred));

        let p = k.fresh_atom("p");
        let pair_pred_p = k.app(pair_pred, &[p]);
        let pair_ab_p = normalize_term(&mut k, pair_pred_p);
        let inner = forall_predicate(&k, pair_ab_p);

        let x = k.fresh_atom("x");
        let inner_x = k.app(inner, &[x]);
        let body = normalize_term(&mut k, inner_x);
        let mem_xp = k.app(c.mem, &[x, p]);
        let x_eq_a = k.app(c.eq, &[x, a]);
        let x_eq_b = k.app(c.eq, &[x, b]);
        let disjunction = k.app(c.or, &[x_eq_a, x_eq_b]);
        let expected = k.app(c.eq, &[mem_xp, disjunction]);
        assert_eq!(body, expected, "Pair a b p at fresh x");

        // Swapping a and b swaps the disjunct order.
        let swapped = k.ax_pair(b, a).expect("ax_pair(b,a)");
        let swapped_norm = normalize_theorem(&mut k, swapped);
        let swapped_pred = exists_predicate(&k, swapped_norm.prop());
        let swapped_pred_p = k.app(swapped_pred, &[p]);
        let swapped_p = normalize_term(&mut k, swapped_pred_p);
        let swapped_inner = forall_predicate(&k, swapped_p);
        let swapped_inner_x = k.app(swapped_inner, &[x]);
        let swapped_body = normalize_term(&mut k, swapped_inner_x);
        let swapped_or = k.app(c.or, &[x_eq_b, x_eq_a]);
        let swapped_expected = k.app(c.eq, &[mem_xp, swapped_or]);
        assert_eq!(swapped_body, swapped_expected, "Pair b a p at fresh x");
        assert_ne!(body, swapped_body, "parameter order is visible");
    }
}

#[test]
fn set_axioms_reject_prop_and_function_arguments_and_roll_back() {
    for theory in [Theory::Zf, Theory::Zfc] {
        // ax_ext: a pinned to Prop; b must not be polluted by the failed check.
        let mut k = Kernel::with_theory(theory);
        let a = k.fresh_atom("a");
        let b = k.fresh_atom("b");
        k.ensure_prop(a).expect("pin a : Prop");
        let err = k.ax_ext(a, b).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::IllSorted);
        k.ensure_prop(b)
            .expect("failed ax_ext must roll back b's sort");
        k.ensure_prop(a).expect("a stays Prop");

        // ax_ext: b pinned to Prop; a must stay unpolluted.
        let mut k = Kernel::with_theory(theory);
        let a = k.fresh_atom("a");
        let b = k.fresh_atom("b");
        k.ensure_prop(b).expect("pin b : Prop");
        let err = k.ax_ext(a, b).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::IllSorted);
        k.ensure_prop(a)
            .expect("failed ax_ext must roll back a's sort");

        // ax_ext: function argument.
        let mut k = Kernel::with_theory(theory);
        let f = k.fresh_atom("f");
        let b = k.fresh_atom("b");
        pin_function(&mut k, f);
        let err = k.ax_ext(f, b).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::IllSorted);
        k.ensure_prop(b)
            .expect("failed ax_ext must roll back b's sort");

        // ax_pair: Prop and function arguments.
        let mut k = Kernel::with_theory(theory);
        let a = k.fresh_atom("a");
        let b = k.fresh_atom("b");
        k.ensure_prop(a).expect("pin a : Prop");
        let err = k.ax_pair(a, b).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::IllSorted);
        k.ensure_prop(b)
            .expect("failed ax_pair must roll back b's sort");

        let mut k = Kernel::with_theory(theory);
        let a = k.fresh_atom("a");
        let b = k.fresh_atom("b");
        pin_function(&mut k, b);
        let err = k.ax_pair(a, b).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::IllSorted);
        k.ensure_prop(a)
            .expect("failed ax_pair must roll back a's sort");
    }
}

#[test]
fn set_axioms_are_rejected_in_pa_without_pollution() {
    // Fresh arguments: the constructor itself rejects, before any sort check.
    let mut k = Kernel::new();
    let c = k.consts();
    let a = k.fresh_atom("a");
    let b = k.fresh_atom("b");
    let err = k.ax_ext(a, b).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::IllSorted);
    assert!(err.detail().contains("ax_ext"));
    k.ensure_prop(a).expect("failed ax_ext must not pin a");
    k.ensure_prop(b).expect("failed ax_ext must not pin b");

    let a = k.fresh_atom("a2");
    let b = k.fresh_atom("b2");
    let err = k.ax_pair(a, b).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::IllSorted);
    assert!(err.detail().contains("ax_pair"));
    k.ensure_prop(a).expect("failed ax_pair must not pin a");
    k.ensure_prop(b).expect("failed ax_pair must not pin b");

    let e = k.fresh_atom("e");
    let err = k.ax_empty().unwrap_err();
    assert_eq!(err.kind(), ErrorKind::IllSorted);
    assert!(err.detail().contains("ax_empty"));
    // `∈` is an ordinary PA parameter: a failed set axiom must not pin it.
    let natp_mem = k.app(c.natp, &[c.mem]);
    k.ensure_prop(natp_mem)
        .expect("failed ax_empty must not pin ∈");
    k.ensure_prop(e)
        .expect("failed ax_empty must not pin a parameter");

    // Even with Nat-sorted arguments, where a pure sort check might succeed by
    // treating `∈` as a Nat predicate, the set-only axiom is unavailable in PA.
    let mut k = Kernel::new();
    let c = k.consts();
    let a = k.fresh_atom("a");
    let b = k.fresh_atom("b");
    let natp_a = k.app(c.natp, &[a]);
    let natp_b = k.app(c.natp, &[b]);
    k.ensure_prop(natp_a).expect("a : Nat");
    k.ensure_prop(natp_b).expect("b : Nat");
    assert_eq!(k.ax_ext(a, b).unwrap_err().kind(), ErrorKind::IllSorted);
    assert_eq!(k.ax_pair(a, b).unwrap_err().kind(), ErrorKind::IllSorted);
    assert_eq!(k.ax_empty().unwrap_err().kind(), ErrorKind::IllSorted);
    // The failed calls did not turn the pinned Nat parameters into anything.
    k.ensure_prop(natp_a).expect("a remains Nat");
    k.ensure_prop(natp_b).expect("b remains Nat");
}
