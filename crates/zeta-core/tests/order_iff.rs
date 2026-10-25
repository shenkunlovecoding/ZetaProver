//! Kernel-level reference proofs for the primitive order relations and for
//! equivalence introduction.
//!
//! `≤` and `<` are `Nat -> Nat -> Prop` constants.  The strict relation is
//! bridged to the weak one by `ax_lt_le_succ` / `ax_le_succ_lt`, so the usual
//! Peano facts can be derived without a definition of `<` in terms of a
//! disjunction.
//!
//! `ax_iff_intro` is propositional extensionality.  Combined with the existing
//! `ax_iff_left` / `ax_iff_right` eliminators it makes `=` on propositions a
//! complete equivalence.

use zeta_core::{ErrorKind, Kernel, TermId};

fn imp(k: &mut Kernel, a: TermId, b: TermId) -> TermId {
    let c = k.consts();
    k.app(c.imp, &[a, b])
}

fn natp(k: &mut Kernel, t: TermId) -> TermId {
    let c = k.consts();
    k.app(c.natp, &[t])
}

/// Compares a freshly built theorem's proposition with an expected term.
///
/// Taking both values as locals avoids nested mutable/immutable borrows of the
/// kernel in one expression.
macro_rules! assert_prop {
    ($k:expr, $thm:expr, $expected:expr) => {{
        let thm = $thm;
        let expected = $expected;
        assert_eq!($k.rpn(thm.prop()), $k.rpn(expected));
    }};
}

#[test]
fn order_axioms_have_the_expected_shapes() {
    let mut k = Kernel::new();
    let c = k.consts();
    let x = k.atom("x");
    let y = k.atom("y");
    let z = k.atom("z");
    let sx = k.app(c.succ, &[x]);
    let sy = k.app(c.succ, &[y]);

    let le_xx = k.app(c.le, &[x, x]);
    assert_prop!(k, k.ax_le_refl(x).unwrap(), le_xx);

    let le_zero_x = k.app(c.le, &[c.zero, x]);
    assert_prop!(k, k.ax_le_zero(x).unwrap(), le_zero_x);

    let le_x_sx = k.app(c.le, &[x, sx]);
    assert_prop!(k, k.ax_le_succ(x).unwrap(), le_x_sx);

    let le_xy = k.app(c.le, &[x, y]);
    let le_yz = k.app(c.le, &[y, z]);
    let le_xz = k.app(c.le, &[x, z]);
    let inner = imp(&mut k, le_yz, le_xz);
    let trans_expected = imp(&mut k, le_xy, inner);
    assert_prop!(k, k.ax_le_trans(x, y, z).unwrap(), trans_expected);

    let le_yx = k.app(c.le, &[y, x]);
    let eq_xy = k.app(c.eq, &[x, y]);
    let inner = imp(&mut k, le_yx, eq_xy);
    let antisym_expected = imp(&mut k, le_xy, inner);
    assert_prop!(k, k.ax_le_antisym(x, y).unwrap(), antisym_expected);

    let le_sx_sy = k.app(c.le, &[sx, sy]);
    let congr_expected = imp(&mut k, le_xy, le_sx_sy);
    assert_prop!(k, k.ax_le_succ_congr(x, y).unwrap(), congr_expected);
    let reflect_expected = imp(&mut k, le_sx_sy, le_xy);
    assert_prop!(k, k.ax_le_succ_reflect(x, y).unwrap(), reflect_expected);

    let lt_xy = k.app(c.lt, &[x, y]);
    let le_sx_y = k.app(c.le, &[sx, y]);
    let lt_to_le = imp(&mut k, lt_xy, le_sx_y);
    assert_prop!(k, k.ax_lt_le_succ(x, y).unwrap(), lt_to_le);
    let le_succ_to_lt = imp(&mut k, le_sx_y, lt_xy);
    assert_prop!(k, k.ax_le_succ_lt(x, y).unwrap(), le_succ_to_lt);

    let lt_x_zero = k.app(c.lt, &[x, c.zero]);
    let not_lt_zero = imp(&mut k, lt_x_zero, c.falsity);
    assert_prop!(k, k.ax_not_lt_zero(x).unwrap(), not_lt_zero);
}

#[test]
fn proves_x_less_than_succ_x() {
    let mut k = Kernel::new();
    let c = k.consts();
    let x = k.atom("x");
    let sx = k.app(c.succ, &[x]);

    let refl = k.ax_le_refl(sx).expect("succ x ≤ succ x");
    let bridge = k
        .ax_le_succ_lt(x, sx)
        .expect("succ x ≤ succ x → x < succ x");
    let lt = k.mp(&refl, &bridge).expect("x < succ x");
    assert_eq!(k.rpn(lt.prop()), "(x (x succ) <)");
    assert!(lt.is_closed());
}

#[test]
fn proves_zero_le_succ_zero_from_reflexivity_and_transitivity() {
    let mut k = Kernel::new();
    let c = k.consts();
    let one = k.app(c.succ, &[c.zero]);

    let zero_le_one = k.ax_le_zero(one).expect("0 ≤ 1");
    let one_le_one = k.ax_le_refl(one).expect("1 ≤ 1");
    let trans = k
        .ax_le_trans(c.zero, one, one)
        .expect("0 ≤ 1 → 1 ≤ 1 → 0 ≤ 1");
    let after_first = k.mp(&zero_le_one, &trans).expect("1 ≤ 1 → 0 ≤ 1");
    let goal = k.mp(&one_le_one, &after_first).expect("0 ≤ 1");
    assert_eq!(k.rpn(goal.prop()), "(0 (0 succ) ≤)");
    assert!(goal.is_closed());
}

#[test]
fn iff_intro_produces_a_proposition_equality() {
    let mut k = Kernel::new();
    let c = k.consts();
    let p = natp(&mut k, c.zero);
    let i_zero = k.app(c.comb_i, &[c.zero]);
    let q = natp(&mut k, i_zero);

    // p → q and q → p, obtained by rewriting `0` and `I 0`.
    let i_eq = k.ax_i(c.zero).expect("I 0 = 0");
    let sym = k.ax_eq_sym(i_zero, c.zero).expect("symmetry");
    let zero_eq_i = k.mp(&i_eq, &sym).expect("0 = I 0");

    let h_p = k.assume(p).expect("p");
    let h_q = k.rewrite(&zero_eq_i, &h_p).expect("q");
    let p_imp_q = k.deduct(&h_q, p).expect("p → q");

    let h_q2 = k.assume(q).expect("q");
    let h_p2 = k.rewrite(&i_eq, &h_q2).expect("p");
    let q_imp_p = k.deduct(&h_p2, q).expect("q → p");

    let intro = k.ax_iff_intro(p, q).expect("iff intro");
    let after_forward = k.mp(&p_imp_q, &intro).expect("(q → p) → p = q");
    let equality = k.mp(&q_imp_p, &after_forward).expect("p = q");
    let expected = k.app(c.eq, &[p, q]);
    assert_eq!(k.rpn(equality.prop()), k.rpn(expected));
    assert!(equality.is_closed());

    // Completeness: recover both directions from the equality.
    let left = k.ax_iff_left(p, q).expect("left");
    let forward = k.mp(&equality, &left).expect("p → q");
    assert_eq!(forward.prop(), p_imp_q.prop());
    let right = k.ax_iff_right(p, q).expect("right");
    let backward = k.mp(&equality, &right).expect("q → p");
    assert_eq!(backward.prop(), q_imp_p.prop());
}

#[test]
fn iff_intro_rejects_a_mismatched_backward_premise() {
    let mut k = Kernel::new();
    let c = k.consts();
    let p = natp(&mut k, c.zero);
    let i_zero = k.app(c.comb_i, &[c.zero]);
    let q = natp(&mut k, i_zero);

    let i_eq = k.ax_i(c.zero).expect("I 0 = 0");
    let sym = k.ax_eq_sym(i_zero, c.zero).expect("symmetry");
    let zero_eq_i = k.mp(&i_eq, &sym).expect("0 = I 0");

    let h_p = k.assume(p).expect("p");
    let h_q = k.rewrite(&zero_eq_i, &h_p).expect("q");
    let p_imp_q = k.deduct(&h_q, p).expect("p → q");

    let intro = k.ax_iff_intro(p, q).expect("iff intro");
    let after = k.mp(&p_imp_q, &intro).expect("(q → p) → p = q");
    // `after` expects `q → p`, but `p → q` is a different proposition here.
    let err = k.mp(&p_imp_q, &after).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::MpMismatch);
}

#[test]
fn order_rejects_proposition_arguments() {
    let mut k = Kernel::new();
    let zero = k.consts().zero;
    let p = natp(&mut k, zero);
    let err = k.ax_le_refl(p).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::IllSorted);

    let err = k.ax_not_lt_zero(p).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::IllSorted);
}

#[test]
fn iff_intro_rejects_non_proposition_arguments() {
    let mut k = Kernel::new();
    let c = k.consts();
    let err = k.ax_iff_intro(c.zero, c.zero).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::IllSorted);
}

#[test]
fn order_relations_are_props_over_naturals() {
    let mut k = Kernel::new();
    let c = k.consts();
    let le = k.app(c.le, &[c.zero, c.zero]);
    k.ensure_prop(le).expect("0 ≤ 0 is a proposition");
    let lt = k.app(c.lt, &[c.zero, c.zero]);
    k.ensure_prop(lt).expect("0 < 0 is a proposition");
    let bad = k.app(c.le, &[c.falsity, c.zero]);
    let err = k.ensure_prop(bad).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::IllSorted);
}
