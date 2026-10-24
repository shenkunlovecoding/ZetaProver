//! End-to-end kernel test: `0 + 0 = 0`.
//!
//! This test constructs the proof directly through the trusted kernel API, with
//! no parser or script tooling involved.

use zeta_core::{Kernel, TermId};

fn plus(a: TermId, b: TermId, k: &mut Kernel) -> TermId {
    k.app(k.consts().plus, &[a, b])
}

fn eq(a: TermId, b: TermId, k: &mut Kernel) -> TermId {
    k.app(k.consts().eq, &[a, b])
}

#[test]
fn zero_plus_zero() {
    let mut k = Kernel::new();
    let c = k.consts();
    let zero = c.zero;

    // G = C + 0          (λx. x + 0)
    let g = k.app(c.comb_c, &[c.plus, zero]);
    // A = Φ = G I        (λx. G x = I x)
    let a = k.app(c.comb_phi, &[c.eq, g, c.comb_i]);
    // P = Φ → natp A     (λx. natp x → A x)
    let p = k.app(c.comb_phi, &[c.imp, c.natp, a]);
    assert_eq!(p, k.plus_zero_pred(), "encoding matches the axiom");

    // ⊢ ∀P
    let plus0 = k.ax_plus_0().expect("plus_0 axiom");
    // ⊢ (∀P) → (P 0)
    let inst = k.ax_forall_inst(p, zero).expect("instantiate plus_0");
    // ⊢ P 0
    let step1 = k.mp(&plus0, &inst).expect("MP on plus_0");

    // ⊢ (P 0) = (natp 0 → A 0)
    let phi_unfold = k.ax_phi(c.imp, c.natp, a, zero).expect("unfold Φ");
    let step2 = k.rewrite(&phi_unfold, &step1).expect("unfold Φ in P 0");

    // ⊢ (A 0) = (G 0 = I 0)
    let a_unfold = k.ax_phi(c.eq, g, c.comb_i, zero).expect("unfold A");
    let step3 = k.rewrite(&a_unfold, &step2).expect("unfold Φ in A 0");

    // ⊢ (G 0) = (0 + 0)
    let c_unfold = k.ax_c(c.plus, zero, zero).expect("unfold C");
    let step4 = k.rewrite(&c_unfold, &step3).expect("unfold C in G 0");

    // ⊢ (I 0) = 0
    let i_unfold = k.ax_i(zero).expect("unfold I");
    let step5 = k.rewrite(&i_unfold, &step4).expect("unfold I in I 0");

    // ⊢ natp 0
    let natp0 = k.ax_natp_0().expect("natp 0");
    // ⊢ 0 + 0 = 0
    let goal = k.mp(&natp0, &step5).expect("MP on natp 0");

    let sum = plus(zero, zero, &mut k);
    let expected = eq(sum, zero, &mut k);
    assert_eq!(goal.prop(), expected);
    assert_eq!(k.rpn(goal.prop()), "((0 0 +) 0 =)");
}

#[test]
fn one_plus_zero() {
    let mut k = Kernel::new();
    let c = k.consts();
    let zero = c.zero;
    let one = k.app(c.succ, &[zero]);

    // ---- natp (succ 0) via the quantified successor axiom -----------------
    let succ_pred = k.natp_succ_pred();
    let nsucc = k.ax_natp_succ().expect("natp succ");
    let inst = k
        .ax_forall_inst(succ_pred, zero)
        .expect("instantiate natp_succ");
    let step0 = k.mp(&nsucc, &inst).expect("instantiate natp_succ");

    let succ_case = k.app(c.comb_b, &[c.natp, c.succ]);
    let b_unfold = k.ax_phi(c.imp, c.natp, succ_case, zero).expect("unfold Φ");
    let step1 = k.rewrite(&b_unfold, &step0).expect("unfold Φ in natp_succ");

    let succ_unfold = k.ax_b(c.natp, c.succ, zero).expect("unfold B");
    let step2 = k
        .rewrite(&succ_unfold, &step1)
        .expect("unfold B in natp_succ");

    let natp0 = k.ax_natp_0().expect("natp 0");
    let natp_one = k.mp(&natp0, &step2).expect("natp (succ 0)");

    // ---- (succ 0) + 0 = succ 0 via plus_0 at succ 0 ------------------------
    let p = k.plus_zero_pred();
    let plus0 = k.ax_plus_0().expect("plus_0 axiom");
    let inst = k.ax_forall_inst(p, one).expect("instantiate plus_0");
    let step3 = k.mp(&plus0, &inst).expect("instantiate plus_0 at succ 0");

    let g = k.app(c.comb_c, &[c.plus, zero]);
    let a = k.app(c.comb_phi, &[c.eq, g, c.comb_i]);

    let phi_unfold = k.ax_phi(c.imp, c.natp, a, one).expect("unfold Φ");
    let step4 = k.rewrite(&phi_unfold, &step3).expect("unfold Φ in plus_0");

    let a_unfold = k.ax_phi(c.eq, g, c.comb_i, one).expect("unfold A");
    let step5 = k
        .rewrite(&a_unfold, &step4)
        .expect("unfold Φ in A (succ 0)");

    let c_unfold = k.ax_c(c.plus, zero, one).expect("unfold C");
    let step6 = k
        .rewrite(&c_unfold, &step5)
        .expect("unfold C in G (succ 0)");

    let i_unfold = k.ax_i(one).expect("unfold I");
    let step7 = k.rewrite(&i_unfold, &step6).expect("unfold I at succ 0");

    let goal = k.mp(&natp_one, &step7).expect("MP on natp (succ 0)");

    let sum = plus(one, zero, &mut k);
    let expected = eq(sum, one, &mut k);
    assert_eq!(goal.prop(), expected);
    assert_eq!(k.rpn(goal.prop()), "(((0 succ) 0 +) (0 succ) =)");
}
