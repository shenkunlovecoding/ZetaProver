//! Kernel-level reference proofs for the existential quantifier.
//!
//! These tests build `ax_ex_intro` and `ex_elim` directly, without the parser
//! or the untrusted macros.  The readable target is
//!
//! ```text
//! (∃n. n = 0) → (∃n. 0 = n)
//! ```
//!
//! The elimination rule shares the eigenparameter condition with
//! `forall_intro`: the parameter must not occur in the predicate, in the
//! conclusion or in an open hypothesis.

use zeta_core::{ErrorKind, Kernel, TermId, Thm};

fn imp(k: &mut Kernel, a: TermId, b: TermId) -> TermId {
    let c = k.consts();
    k.app(c.imp, &[a, b])
}

fn exists_term(k: &mut Kernel, p: TermId) -> TermId {
    let c = k.consts();
    k.app(c.exists, &[p])
}

fn forall_term(k: &mut Kernel, p: TermId) -> TermId {
    let c = k.consts();
    k.app(c.forall, &[p])
}

/// `p = C(=, 0) = λn. n = 0`.
fn zero_pred(k: &mut Kernel) -> TermId {
    let c = k.consts();
    k.app(c.comb_c, &[c.eq, c.zero])
}

/// `q = = 0 = λn. 0 = n`.
fn flipped_zero_pred(k: &mut Kernel) -> TermId {
    let c = k.consts();
    k.app(c.eq, &[c.zero])
}

/// Proves `p 0`, where `p = λn. n = 0`, by folding the normal form `0 = 0`.
fn prove_zero_instance(k: &mut Kernel, p: TermId) -> Thm {
    let c = k.consts();
    let instance = k.app(p, &[c.zero]);
    let body = k.app(c.eq, &[c.zero, c.zero]);
    let reduction = k.ax_c(c.eq, c.zero, c.zero).expect("C unfold");
    assert_eq!(reduction.prop(), k.app(c.eq, &[instance, body]));
    let sym = k.ax_eq_sym(instance, body).expect("symmetry");
    let reversed = k.mp(&reduction, &sym).expect("body = instance");
    let refl = k.ax_eq_refl(c.zero).expect("0 = 0");
    k.rewrite(&reversed, &refl).expect("p 0")
}

/// Under the hypothesis `p x`, derive the normal form `x = 0`.
fn normalize_hypothesis(k: &mut Kernel, _p: TermId, x: TermId, h: &Thm) -> Thm {
    let c = k.consts();
    // `ax_c` gives `p x = (x = 0)`; rewriting the hypothesis folds it.
    let reduction = k.ax_c(c.eq, c.zero, x).expect("C unfold");
    k.rewrite(&reduction, h).expect("x = 0")
}

#[test]
fn ex_intro_has_the_expected_shape() {
    let mut k = Kernel::new();
    let c = k.consts();
    let p = zero_pred(&mut k);
    let thm = k.ax_ex_intro(p, c.zero).expect("ex intro");
    let p_zero = k.app(p, &[c.zero]);
    let ex_p = exists_term(&mut k, p);
    let expected = imp(&mut k, p_zero, ex_p);
    assert_eq!(k.rpn(thm.prop()), k.rpn(expected));
    assert!(thm.is_closed());
}

#[test]
fn ex_elim_closes_the_flipped_existential() {
    let mut k = Kernel::new();
    let c = k.consts();
    let p = zero_pred(&mut k);
    let q = flipped_zero_pred(&mut k);
    let x = k.atom("x");

    // ∃p, from the introduction axiom and p 0.
    let p_zero = prove_zero_instance(&mut k, p);
    let intro_p = k.ax_ex_intro(p, c.zero).expect("p 0 → ∃p");
    let ex_p = k.mp(&p_zero, &intro_p).expect("∃p");
    assert!(ex_p.is_closed());

    // Under ∃p and p x, derive ∃q by symmetry.
    let ex_p_prop = exists_term(&mut k, p);
    let p_x = k.app(p, &[x]);
    let h_ex = k.assume(ex_p_prop).expect("assume ∃p");
    let h_px = k.assume(p_x).expect("assume p x");
    let normal = normalize_hypothesis(&mut k, p, x, &h_px);

    let zero_eq_x_imp = k.ax_eq_sym(x, c.zero).expect("x = 0 → 0 = x");
    let zero_eq_x = k.mp(&normal, &zero_eq_x_imp).expect("0 = x");

    let intro_q = k.ax_ex_intro(q, x).expect("q x → ∃q");
    let ex_q = k.mp(&zero_eq_x, &intro_q).expect("∃q");

    let body = k.deduct(&ex_q, p_x).expect("p x → ∃q");
    let ex_q_prop = exists_term(&mut k, q);
    let elim = k.ex_elim(p, x, ex_q_prop, &h_ex, &body).expect("ex_elim");
    let goal = k.deduct(&elim, ex_p_prop).expect("(∃p) → ∃q");
    assert!(goal.is_closed());
    assert_eq!(k.rpn(goal.prop()), "(((= 0 C) ∃) ((0 =) ∃) →)");
}

#[test]
fn ex_elim_rejects_a_parameter_occurring_in_the_conclusion() {
    let mut k = Kernel::new();
    let c = k.consts();
    let p = zero_pred(&mut k);
    let x = k.atom("x");
    let p_x = k.app(p, &[x]);

    let p_zero = prove_zero_instance(&mut k, p);
    let intro_p = k.ax_ex_intro(p, c.zero).expect("p 0 → ∃p");
    let ex_p = k.mp(&p_zero, &intro_p).expect("∃p");
    let h_px = k.assume(p_x).expect("assume p x");
    let body = k.deduct(&h_px, p_x).expect("p x → p x");

    // q = p x contains the eigenparameter.
    let err = k.ex_elim(p, x, p_x, &ex_p, &body).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::NotFresh);
}

#[test]
fn ex_elim_rejects_a_parameter_occurring_in_a_hypothesis() {
    let mut k = Kernel::new();
    let c = k.consts();
    let p = zero_pred(&mut k);
    let x = k.atom("x");
    let p_x = k.app(p, &[x]);
    let q = k.app(c.eq, &[c.zero, c.zero]);

    let p_zero = prove_zero_instance(&mut k, p);
    let intro_p = k.ax_ex_intro(p, c.zero).expect("p 0 → ∃p");
    let ex_p = k.mp(&p_zero, &intro_p).expect("∃p");

    // The body's proposition is fine, but its hypothesis set contains
    // `p x → q`, which mentions x.
    let body_prop = imp(&mut k, p_x, q);
    let body = k.assume(body_prop).expect("assume p x → q");
    let err = k.ex_elim(p, x, q, &ex_p, &body).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::NotFresh);
}

#[test]
fn ex_elim_rejects_a_wrong_body() {
    let mut k = Kernel::new();
    let c = k.consts();
    let p = zero_pred(&mut k);
    let x = k.atom("x");
    let q = k.app(c.eq, &[c.zero, c.zero]);

    let p_zero = prove_zero_instance(&mut k, p);
    let intro_p = k.ax_ex_intro(p, c.zero).expect("p 0 → ∃p");
    let ex_p = k.mp(&p_zero, &intro_p).expect("∃p");
    // `∃p` is not the required implication `p x → q`.
    let err = k.ex_elim(p, x, q, &ex_p, &ex_p).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::NotAnInstance);
}

#[test]
fn exists_quantifier_is_ill_sorted_over_a_non_predicate() {
    let mut k = Kernel::new();
    let c = k.consts();
    let exists_zero = k.app(c.exists, &[c.zero]);
    let err = k.ensure_prop(exists_zero).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::IllSorted);
}

#[test]
fn existential_and_universal_share_the_nat_predicate_sort() {
    let mut k = Kernel::new();
    let p = k.natp_succ_pred();
    let ex = exists_term(&mut k, p);
    let univ = forall_term(&mut k, p);
    k.ensure_prop(ex)
        .expect("∃ accepts the same predicate as ∀");
    k.ensure_prop(univ).expect("∀ accepts the same predicate");
    assert_ne!(ex, univ);
}
