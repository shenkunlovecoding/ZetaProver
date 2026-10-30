//! Multiplication: the two Peano recursion equations plus `natp` closure.
//!
//! `x * 0 = 0` is unguarded so a proof can eliminate `t * 0` before knowing
//! `natp t`; the successor equation is guarded on both arguments, mirroring
//! the addition recursion axiom.  All three schemas go through the same
//! transactional sort gate as every other axiom.

use zeta_core::{ErrorKind, Kernel};

#[test]
fn multiplication_axioms_have_the_expected_shapes() {
    let mut k = Kernel::new();
    let x = k.atom("x");
    let y = k.atom("y");

    let zero = k.ax_mul_0(x).unwrap();
    assert!(zero.is_closed());
    assert_eq!(k.rpn(zero.prop()), "((x 0 *) 0 =)");

    let succ = k.ax_mul_succ(x, y).unwrap();
    assert!(succ.is_closed());
    assert_eq!(
        k.rpn(succ.prop()),
        "((x natp) ((y natp) ((x (y succ) *) (x (x y *) +) =) →) →)"
    );

    let closure = k.ax_natp_mul(x, y).unwrap();
    assert!(closure.is_closed());
    assert_eq!(
        k.rpn(closure.prop()),
        "((x natp) ((y natp) ((x y *) natp) →) →)"
    );
}

#[test]
fn multiplication_requires_nat_arguments() {
    let mut k = Kernel::new();
    let c = k.consts();
    let proposition = k.app(c.natp, &[c.zero]); // natp 0 : Prop

    // `*` is Nat -> Nat -> Nat, so a proposition argument is ill sorted.
    let applied = k.app(c.mul, &[proposition, c.zero]);
    let equation = k.app(c.eq, &[applied, c.zero]);
    assert_eq!(
        k.ensure_prop(equation).unwrap_err().kind(),
        ErrorKind::IllSorted
    );

    // The axiom schema itself applies the same gate.
    assert_eq!(
        k.ax_mul_succ(proposition, c.zero).unwrap_err().kind(),
        ErrorKind::IllSorted
    );
    assert_eq!(
        k.ax_natp_mul(c.zero, proposition).unwrap_err().kind(),
        ErrorKind::IllSorted
    );
}

#[test]
fn a_rejected_multiplication_instance_does_not_pin_parameters() {
    let mut k = Kernel::new();
    let c = k.consts();
    let q = k.atom("q");

    // `succ q` forces `q : Nat`, and the second factor is a proposition, so
    // the whole check must fail transactionally.
    let succ_q = k.app(c.succ, &[q]);
    let proposition = k.app(c.natp, &[c.zero]);
    let bad = k.app(c.mul, &[succ_q, proposition]);
    assert_eq!(k.ensure_prop(bad).unwrap_err().kind(), ErrorKind::IllSorted);

    // The rolled-back check must not have pinned `q`: it is still usable as a
    // proposition afterwards.
    k.assume(q).expect("failed multiplication must not pin q");
}
