//! Milestone 3 at the trusted-kernel level:
//!
//! ```text
//! ∀n. natp n → 0 + n = n
//! ```
//!
//! This is the first proof in the repository that needs a *genuine* induction
//! step.  It uses three additions that land together:
//!
//! 1. the successor recursion equation `x + succ y = succ (x + y)` for `+`;
//! 2. explicit hypothesis sets and `assume` / `deduct` / `close`, so the
//!    induction step can be proved conditionally and then discharged;
//! 3. the existing `ax_nat_ind` schema, now actually usable end to end.
//!
//! The script-level twin is `examples/zero_plus_universal.zp`.

use zeta_core::{ErrorKind, Kernel, TermId, Thm};

fn natp(k: &mut Kernel, t: TermId) -> TermId {
    let c = k.consts();
    k.app(c.natp, &[t])
}

fn eq(k: &mut Kernel, a: TermId, b: TermId) -> TermId {
    let c = k.consts();
    k.app(c.eq, &[a, b])
}

fn imp(k: &mut Kernel, a: TermId, b: TermId) -> TermId {
    let c = k.consts();
    k.app(c.imp, &[a, b])
}

/// `⊢ 0 + 0 = 0`, derived from the right-zero axiom and `natp 0`.
fn prove_zero_plus_zero(k: &mut Kernel) -> Thm {
    let c = k.consts();
    let zero = c.zero;

    let plus0 = k.ax_plus_0().expect("plus_0 axiom");
    let p0 = k.plus_zero_pred();
    let inst = k.ax_forall_inst(p0, zero).expect("(∀P) → P 0");
    let at0 = k.mp(&plus0, &inst).expect("P 0");

    let g = k.app(c.comb_c, &[c.plus, zero]);
    let a = k.app(c.comb_phi, &[c.eq, g, c.comb_i]);
    let phi_p = k.ax_phi(c.imp, c.natp, a, zero).expect("unfold Φ");
    let u1 = k.rewrite(&phi_p, &at0).expect("natp 0 → A 0");

    let phi_a = k.ax_phi(c.eq, g, c.comb_i, zero).expect("unfold A");
    let u2 = k.rewrite(&phi_a, &u1).expect("natp 0 → G 0 = I 0");

    let c0 = k.ax_c(c.plus, zero, zero).expect("unfold C");
    let u3 = k.rewrite(&c0, &u2).expect("natp 0 → 0 + 0 = I 0");

    let i0 = k.ax_i(zero).expect("unfold I");
    let u4 = k.rewrite(&i0, &u3).expect("natp 0 → 0 + 0 = 0");

    let natp0 = k.ax_natp_0().expect("natp 0");
    k.mp(&natp0, &u4).expect("0 + 0 = 0")
}

/// The induction predicate `p = λn. 0 + n = n` and its step body terms.
struct Predicate {
    p: TermId,
    succ_case: TermId,
    step_body: TermId,
    step_pred: TermId,
    target_pred: TermId,
}

fn predicate(k: &mut Kernel) -> Predicate {
    let c = k.consts();
    let p = k.zero_plus_pred();
    let succ_case = k.app(c.comb_b, &[p, c.succ]);
    let step_body = k.app(c.comb_phi, &[c.imp, p, succ_case]);
    let step_pred = k.app(c.comb_phi, &[c.imp, c.natp, step_body]);
    let target_pred = k.app(c.comb_phi, &[c.imp, c.natp, p]);
    Predicate {
        p,
        succ_case,
        step_body,
        step_pred,
        target_pred,
    }
}

/// `⊢ ∀n. natp n → 0 + n = n`.
fn prove_zero_plus_universal(k: &mut Kernel) -> Thm {
    let c = k.consts();
    let zero = c.zero;
    let x = k.atom("x");
    let Predicate {
        p,
        succ_case,
        step_body,
        step_pred,
        target_pred,
    } = predicate(k);

    // ---------------------------------------------------------------
    // Base case: p 0 is `0 + 0 = 0`.
    // ---------------------------------------------------------------
    let zero_plus_zero = prove_zero_plus_zero(k);
    let p_0 = k.app(p, &[zero]);
    let zero_plus = k.app(c.plus, &[zero]);
    let phi_base = k
        .ax_phi(c.eq, zero_plus, c.comb_i, zero)
        .expect("p 0 = (0 + 0 = I 0)");
    let i0 = k.ax_i(zero).expect("I 0 = 0");
    let phi_base_i = k.rewrite(&i0, &phi_base).expect("p 0 = (0 + 0 = 0)");
    let sum00 = k.app(c.plus, &[zero, zero]);
    let eq00 = eq(k, sum00, zero);
    let sym_base = k.ax_eq_sym(p_0, eq00).expect("symmetry of p 0");
    let fold_base = k.mp(&phi_base_i, &sym_base).expect("(0 + 0 = 0) = p 0");
    let base = k.rewrite(&fold_base, &zero_plus_zero).expect("p 0");
    assert_eq!(base.prop(), p_0);
    assert!(base.is_closed());

    // ---------------------------------------------------------------
    // Step: for an arbitrary x, assume natp x and p x, prove p (succ x).
    // ---------------------------------------------------------------
    let natp_x = natp(k, x);
    let p_x = k.app(p, &[x]);
    let sum_x = k.app(c.plus, &[zero, x]);
    let eq_x = eq(k, sum_x, x);

    let h_natp = k.assume(natp_x).expect("assume natp x");
    let h_ih = k.assume(p_x).expect("assume p x");
    assert!(!h_natp.is_closed());

    // p x unfolds to `0 + x = x`, so the induction hypothesis is an equation.
    let phi_px = k.ax_phi(c.eq, zero_plus, c.comb_i, x).expect("p x unfold");
    let i_x = k.ax_i(x).expect("I x = x");
    let phi_px_i = k.rewrite(&i_x, &phi_px).expect("p x = (0 + x = x)");
    let sym_px = k.ax_eq_sym(p_x, eq_x).expect("symmetry of p x");
    let fold_px = k.mp(&phi_px_i, &sym_px).expect("(0 + x = x) = p x");
    let iff_right = k
        .ax_iff_right(eq_x, p_x)
        .expect("(0 + x = x) = p x ⟹ p x → 0 + x = x");
    let px_imp_eq = k.mp(&fold_px, &iff_right).expect("p x → 0 + x = x");
    let ih_eq = k.mp(&h_ih, &px_imp_eq).expect("0 + x = x");
    assert_eq!(ih_eq.prop(), eq_x);

    // Successor recursion: 0 + succ x = succ (0 + x), then rewrite by the IH.
    let natp0 = k.ax_natp_0().expect("natp 0");
    let plus_succ = k.ax_plus_succ(zero, x).expect("successor recursion");
    let s1 = k
        .mp(&natp0, &plus_succ)
        .expect("natp x → 0 + succ x = succ (0 + x)");
    let s2 = k.mp(&h_natp, &s1).expect("0 + succ x = succ (0 + x)");
    let s3 = k.rewrite(&ih_eq, &s2).expect("0 + succ x = succ x");

    let succ_x = k.app(c.succ, &[x]);
    let p_sx = k.app(p, &[succ_x]);
    let sum_sx = k.app(c.plus, &[zero, succ_x]);
    let eq_sx = eq(k, sum_sx, succ_x);
    assert_eq!(s3.prop(), eq_sx);

    // Fold the equation back into p (succ x).
    let phi_psx = k
        .ax_phi(c.eq, zero_plus, c.comb_i, succ_x)
        .expect("p (succ x) unfold");
    let i_sx = k.ax_i(succ_x).expect("I (succ x) = succ x");
    let phi_psx_i = k
        .rewrite(&i_sx, &phi_psx)
        .expect("p (succ x) = (0 + succ x = succ x)");
    let sym_sx = k.ax_eq_sym(p_sx, eq_sx).expect("symmetry of p (succ x)");
    let fold_sx = k
        .mp(&phi_psx_i, &sym_sx)
        .expect("(0 + succ x = succ x) = p (succ x)");
    let p_sx_thm = k.rewrite(&fold_sx, &s3).expect("p (succ x)");

    // ---------------------------------------------------------------
    // Discharge the two hypotheses.  This is the new deduction layer.
    // ---------------------------------------------------------------
    let step_body_thm = k.deduct(&p_sx_thm, p_x).expect("discharge p x");
    let step_at_x = k.deduct(&step_body_thm, natp_x).expect("discharge natp x");
    assert!(step_at_x.is_closed());
    let p_x_imp_p_sx = imp(k, p_x, p_sx);
    let readable_step = imp(k, natp_x, p_x_imp_p_sx);
    assert_eq!(step_at_x.prop(), readable_step);

    // Fold the readable implication into the point-free `step_pred x`.
    let step_pred_x = k.app(step_pred, &[x]);
    let sp = k
        .ax_phi(c.imp, c.natp, step_body, x)
        .expect("unfold the outer step Φ");
    let sb = k
        .ax_phi(c.imp, p, succ_case, x)
        .expect("unfold the inner step Φ");
    let bs = k.ax_b(p, c.succ, x).expect("unfold B");
    let sp1 = k
        .rewrite(&sb, &sp)
        .expect("step_pred x = natp x → (p x → p succ x)");
    let sp2 = k
        .rewrite(&bs, &sp1)
        .expect("step_pred x = the readable step");
    let sym_step = k
        .ax_eq_sym(step_pred_x, step_at_x.prop())
        .expect("symmetry of the step");
    let fold_step = k.mp(&sp2, &sym_step).expect("readable step = step_pred x");
    let step_x = k.rewrite(&fold_step, &step_at_x).expect("step_pred x");
    assert_eq!(step_x.prop(), step_pred_x);

    let step = k
        .forall_intro(step_pred, x, &step_x)
        .expect("generalize the step over x");
    assert!(step.is_closed());

    // ---------------------------------------------------------------
    // Induction axiom: p 0 → step → ∀n. natp n → p n.
    // ---------------------------------------------------------------
    let ind = k.ax_nat_ind(p).expect("induction schema");
    let after_base = k.mp(&base, &ind).expect("step → conclusion");
    let goal = k.mp(&step, &after_base).expect("conclusion");
    let expected = k.app(c.forall, &[target_pred]);
    assert_eq!(goal.prop(), expected);
    goal
}

#[test]
fn zero_plus_universal() {
    let mut k = Kernel::new();
    let thm = prove_zero_plus_universal(&mut k);
    assert_eq!(k.rpn(thm.prop()), "((→ natp (= (0 +) I Φ) Φ) ∀)");
    assert!(thm.is_closed());
}

#[test]
fn deduction_discharges_one_hypothesis_at_a_time() {
    let mut k = Kernel::new();
    let c = k.consts();
    let p = k.app(c.natp, &[c.zero]);
    let one = k.app(c.succ, &[c.zero]);
    let q = k.app(c.natp, &[one]);

    let h2 = k.assume(q).expect("assume q");
    assert_eq!(k.hypotheses(&h2).expect("hypotheses").len(), 1);
    assert_eq!(k.hypotheses(&h2).expect("hypotheses")[0], q);

    // A closed theorem can be used under a hypothesis; the result stays open
    // with exactly that hypothesis.
    let refl = k.ax_eq_refl(q).expect("q = q");
    let iff = k.ax_iff_left(q, q).expect("(q = q) → (q → q)");
    let q_imp_q = k.mp(&refl, &iff).expect("q → q");
    let q_open = k.mp(&h2, &q_imp_q).expect("q");
    assert_eq!(k.hypotheses(&q_open).expect("hypotheses"), &[q][..]);

    let discharged = k.deduct(&q_open, q).expect("discharge q");
    assert!(discharged.is_closed());
    assert_eq!(discharged.prop(), q_imp_q.prop());

    // Discharging a hypothesis that is not present is rejected, even though
    // p is a perfectly good proposition.
    let err = k.deduct(&discharged, p).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::NotAHypothesis);
}

#[test]
fn close_rejects_an_open_derivation() {
    let mut k = Kernel::new();
    let c = k.consts();
    let p = k.app(c.natp, &[c.zero]);
    let open = k.assume(p).expect("assume p");
    let err = k.close(&open).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::OpenDerivation);
    assert!(err.detail().contains("undischarged"), "{err}");

    let refl = k.ax_eq_refl(p).expect("p = p");
    let iff = k.ax_iff_left(p, p).expect("(p = p) → (p → p)");
    let p_imp_p = k.mp(&refl, &iff).expect("p → p");
    let closed = k.deduct(&open, p).expect("discharge");
    assert!(closed.is_closed());
    assert_eq!(
        k.close(&closed).expect("already closed").prop(),
        p_imp_p.prop()
    );
}

#[test]
fn forall_intro_rejects_an_eigenparameter_occurring_in_a_hypothesis() {
    let mut k = Kernel::new();
    let c = k.consts();
    let x = k.atom("x");
    let natp_x = natp(&mut k, x);
    let h = k.assume(natp_x).expect("assume natp x");

    // The conclusion `natp x` is exactly `natp` applied to x, and `natp` is a
    // constant that does not mention x, so the predicate-freshness condition
    // passes.  Only the hypothesis condition rejects the generalization.
    let err = k.forall_intro(c.natp, x, &h).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::NotFresh);
    assert!(err.detail().contains("undischarged hypothesis"), "{err}");
}

#[test]
fn ax_plus_succ_has_the_recursive_shape() {
    let mut k = Kernel::new();
    let c = k.consts();
    let x = k.atom("x");
    let y = k.atom("y");
    let thm = k.ax_plus_succ(x, y).expect("successor recursion");

    let natp_x = natp(&mut k, x);
    let natp_y = natp(&mut k, y);
    let succ_y = k.app(c.succ, &[y]);
    let lhs = k.app(c.plus, &[x, succ_y]);
    let sum = k.app(c.plus, &[x, y]);
    let rhs = k.app(c.succ, &[sum]);
    let equation = k.app(c.eq, &[lhs, rhs]);

    let guarded = k.app(c.imp, &[natp_y, equation]);
    let expected = k.app(c.imp, &[natp_x, guarded]);
    assert_eq!(thm.prop(), expected);

    // Ill-sorted arguments are rejected by the same sort gate as every other
    // axiom.
    let bad = k.app(c.natp, &[c.zero]);
    let err = k.ax_plus_succ(bad, y).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::IllSorted);
}
