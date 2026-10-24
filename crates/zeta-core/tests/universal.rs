//! Milestone proofs at the trusted-kernel level.
//!
//! These tests build both quantified theorems directly through the kernel API,
//! without the parser, display layer or script executor.  They are the
//! reference denotation for the checked `.zp` examples:
//!
//! ```text
//! M1  ∀n. natp n → natp n
//! M2  ∀n. natp n → n + 0 = n
//! ```
//!
//! In canonical RPN:
//!
//! ```text
//! M1  ((→ natp natp Φ) ∀)
//! M2  ((→ natp (= (+ 0 C) I Φ) Φ) ∀)
//! ```

use zeta_core::{ErrorKind, Kernel, TermId};

fn natp(k: &mut Kernel, t: TermId) -> TermId {
    let c = k.consts();
    k.app(c.natp, &[t])
}

fn identity_pred(k: &mut Kernel) -> TermId {
    let c = k.consts();
    k.app(c.comb_phi, &[c.imp, c.natp, c.natp])
}

/// `⊢ ∀n. natp n → natp n`.
fn prove_identity(k: &mut Kernel) -> zeta_core::Thm {
    let c = k.consts();
    let x = k.atom("x");
    let natp_x = natp(k, x);

    // natp x → natp x, from propositional reflexivity and equivalence
    // elimination.
    let refl = k.ax_eq_refl(natp_x).expect("natp x = natp x");
    let iff = k.ax_iff_left(natp_x, natp_x).expect("iff left");
    let id_imp = k.mp(&refl, &iff).expect("natp x → natp x");

    // Fold the unfolded proposition back into the point-free form:
    // Φ(→, natp, natp, x) = (natp x → natp x).
    let p_id = identity_pred(k);
    let p_x = k.app(p_id, &[x]);
    let phi = k.ax_phi(c.imp, c.natp, c.natp, x).expect("Φ unfold");
    let sym = k
        .ax_eq_sym(p_x, id_imp.prop())
        .expect("symmetry of the Φ equation");
    let fold = k.mp(&phi, &sym).expect("unfolded = P_id x");
    let folded = k.rewrite(&fold, &id_imp).expect("fold into P_id x");

    k.forall_intro(p_id, x, &folded).expect("generalize over x")
}

/// `⊢ ∀n. natp n → n + 0 = n`.
fn prove_plus_zero(k: &mut Kernel) -> zeta_core::Thm {
    let c = k.consts();
    let x = k.atom("x");
    let g = k.app(c.comb_c, &[c.plus, c.zero]);
    let a = k.app(c.comb_phi, &[c.eq, g, c.comb_i]);
    let p = k.app(c.comb_phi, &[c.imp, c.natp, a]);
    assert_eq!(p, k.plus_zero_pred(), "encoding matches the axiom");

    let p_x = k.app(p, &[x]);
    let unfolded = {
        let natp_x = natp(k, x);
        let sum = k.app(c.plus, &[x, c.zero]);
        let equation = k.app(c.eq, &[sum, x]);
        k.app(c.imp, &[natp_x, equation])
    };

    // Instantiate the axiom at the parameter.
    let plus0 = k.ax_plus_0().expect("plus_0 axiom");
    let inst = k.ax_forall_inst(p, x).expect("(∀P) → P x");
    let at_x = k.mp(&plus0, &inst).expect("P x");

    // Unfold the combinator chain in the theorem.
    let phi_p = k.ax_phi(c.imp, c.natp, a, x).expect("unfold the outer Φ");
    let u1 = k.rewrite(&phi_p, &at_x).expect("P x = natp x → A x");

    let phi_a = k.ax_phi(c.eq, g, c.comb_i, x).expect("unfold A");
    let u2 = k.rewrite(&phi_a, &u1).expect("natp x → (G x = I x)");

    let c_eq = k.ax_c(c.plus, c.zero, x).expect("unfold C");
    let u3 = k.rewrite(&c_eq, &u2).expect("natp x → (x + 0 = I x)");

    let i_eq = k.ax_i(x).expect("unfold I");
    let u4 = k.rewrite(&i_eq, &u3).expect("natp x → (x + 0 = x)");
    assert_eq!(
        u4.prop(),
        unfolded,
        "the unfolded body is the readable form"
    );

    // Fold the same chain inside the equation P x = unfolded, then use the
    // symmetric equation to rewrite the theorem back to P x.
    let eq2 = k
        .rewrite(&phi_a, &phi_p)
        .expect("P x = natp x → (G x = I x)");
    let eq3 = k
        .rewrite(&c_eq, &eq2)
        .expect("P x = natp x → (x + 0 = I x)");
    let eq4 = k.rewrite(&i_eq, &eq3).expect("P x = unfolded");
    let sym = k
        .ax_eq_sym(p_x, unfolded)
        .expect("symmetry of the fold equation");
    let fold = k.mp(&eq4, &sym).expect("unfolded = P x");
    let folded = k.rewrite(&fold, &u4).expect("P x");

    k.forall_intro(p, x, &folded).expect("generalize over x")
}

#[test]
fn universal_identity() {
    let mut k = Kernel::new();
    let thm = prove_identity(&mut k);
    assert_eq!(k.rpn(thm.prop()), "((→ natp natp Φ) ∀)");
}

#[test]
fn universal_plus_zero() {
    let mut k = Kernel::new();
    let thm = prove_plus_zero(&mut k);
    assert_eq!(k.rpn(thm.prop()), "((→ natp (= (+ 0 C) I Φ) Φ) ∀)");
}

#[test]
fn universal_plus_zero_instantiates_at_zero() {
    let mut k = Kernel::new();
    let univ = prove_plus_zero(&mut k);
    let c = k.consts();
    let p = k.plus_zero_pred();
    let inst = k.ax_forall_inst(p, c.zero).expect("(∀P) → P 0");
    let at_zero = k.mp(&univ, &inst).expect("P 0");

    // Unfold at 0 down to `natp 0 → 0 + 0 = 0`.
    let g = k.app(c.comb_c, &[c.plus, c.zero]);
    let a = k.app(c.comb_phi, &[c.eq, g, c.comb_i]);
    let phi_p = k.ax_phi(c.imp, c.natp, a, c.zero).expect("Φ");
    let u1 = k.rewrite(&phi_p, &at_zero).expect("unfold outer Φ");
    let phi_a = k.ax_phi(c.eq, g, c.comb_i, c.zero).expect("A");
    let u2 = k.rewrite(&phi_a, &u1).expect("unfold A");
    let c_eq = k.ax_c(c.plus, c.zero, c.zero).expect("C");
    let u3 = k.rewrite(&c_eq, &u2).expect("unfold C");
    let i_eq = k.ax_i(c.zero).expect("I");
    let u4 = k.rewrite(&i_eq, &u3).expect("unfold I");

    let natp0 = k.ax_natp_0().expect("natp 0");
    let equation = k.mp(&natp0, &u4).expect("0 + 0 = 0");
    assert_eq!(k.rpn(equation.prop()), "((0 0 +) 0 =)");
}

#[test]
fn generalizing_over_a_constant_is_rejected() {
    let mut k = Kernel::new();
    let c = k.consts();
    let natp0 = k.ax_natp_0().expect("natp 0");
    // `natp 0` is definitionally `natp` applied to `0`; without the
    // reserved-constant check this would "prove" ∀n. natp n.
    let err = k.forall_intro(c.natp, c.zero, &natp0).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::NotAParameter);
}
