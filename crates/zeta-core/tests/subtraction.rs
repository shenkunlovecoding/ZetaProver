//! Kernel-level shape tests for truncated subtraction, disjunction,
//! function congruence and weakening.

use zeta_core::{Kernel, TermId};

fn natp(k: &mut Kernel, t: TermId) -> TermId {
    let c = k.consts();
    k.app(c.natp, &[t])
}

fn imp(k: &mut Kernel, a: TermId, b: TermId) -> TermId {
    let c = k.consts();
    k.app(c.imp, &[a, b])
}

/// Compares a freshly built theorem's proposition with an expected term.
macro_rules! assert_prop {
    ($k:expr, $thm:expr, $expected:expr) => {{
        let thm = $thm;
        let expected = $expected;
        assert_eq!($k.rpn(thm.prop()), $k.rpn(expected));
    }};
}

#[test]
fn subtraction_axioms_have_the_expected_shapes() {
    let mut k = Kernel::new();
    let c = k.consts();
    let a = k.atom("a");
    let b = k.atom("b");
    let a_minus_0 = k.app(c.sub, &[a, c.zero]);
    let expected = k.app(c.eq, &[a_minus_0, a]);
    assert_prop!(k, k.ax_sub_0(a).unwrap(), expected);

    let zero_minus_b = k.app(c.sub, &[c.zero, b]);
    let expected = k.app(c.eq, &[zero_minus_b, c.zero]);
    assert_prop!(k, k.ax_sub_zero(b).unwrap(), expected);

    let sa = k.app(c.succ, &[a]);
    let sb = k.app(c.succ, &[b]);
    let lhs = k.app(c.sub, &[sa, sb]);
    let rhs = k.app(c.sub, &[a, b]);
    let expected = k.app(c.eq, &[lhs, rhs]);
    assert_prop!(k, k.ax_sub_succ(a, b).unwrap(), expected);

    let nat_a = natp(&mut k, a);
    let nat_b = natp(&mut k, b);
    let sub_ab = k.app(c.sub, &[a, b]);
    let nat_ab = natp(&mut k, sub_ab);
    let inner = imp(&mut k, nat_b, nat_ab);
    let expected = imp(&mut k, nat_a, inner);
    assert_prop!(k, k.ax_natp_sub(a, b).unwrap(), expected);
}

#[test]
fn congr_fun_lifts_an_equation_under_a_function() {
    let mut k = Kernel::new();
    let c = k.consts();
    let a = k.atom("a");
    let refl = k.ax_eq_refl(a).expect("a = a");
    let lifted = k.congr_fun(&refl, c.succ).expect("succ a = succ a");
    assert_eq!(k.rpn(lifted.prop()), "((a succ) (a succ) =)");
    assert!(lifted.is_closed());
}

#[test]
fn disjunction_and_weakening_shapes() {
    let mut k = Kernel::new();
    let c = k.consts();
    let p = natp(&mut k, c.zero);
    let succ_zero = k.app(c.succ, &[c.zero]);
    let q = natp(&mut k, succ_zero);

    let expected_or = k.app(c.or, &[p, q]);
    let expected_left = imp(&mut k, p, expected_or);
    assert_prop!(k, k.ax_or_intro_left(p, q).expect("p → p∨q"), expected_left);

    let expected_right = imp(&mut k, q, expected_or);
    assert_prop!(
        k,
        k.ax_or_intro_right(p, q).expect("q → p∨q"),
        expected_right
    );

    let pr = imp(&mut k, p, p);
    let qr = imp(&mut k, q, p);
    let body = imp(&mut k, qr, p);
    let inner = imp(&mut k, pr, body);
    let or_pq = k.app(c.or, &[p, q]);
    let expected_elim = imp(&mut k, or_pq, inner);
    assert_prop!(k, k.ax_or_elim(p, q, p).expect("or elim"), expected_elim);

    let q_imp_p = imp(&mut k, q, p);
    let expected_a1 = imp(&mut k, p, q_imp_p);
    assert_prop!(k, k.ax_imp_1(p, q).expect("p → (q → p)"), expected_a1);
}

#[test]
fn order_monotonicity_shapes() {
    let mut k = Kernel::new();
    let c = k.consts();
    let x = k.atom("x");
    let y = k.atom("y");
    let z = k.atom("z");

    let xz = k.app(c.plus, &[x, z]);
    let yz = k.app(c.plus, &[y, z]);
    let xy = k.app(c.le, &[x, y]);
    let xy_yz = k.app(c.le, &[xz, yz]);
    let expected = imp(&mut k, xy, xy_yz);
    assert_prop!(k, k.ax_le_plus(x, y, z).unwrap(), expected);

    let zx = k.app(c.plus, &[z, x]);
    let zy = k.app(c.plus, &[z, y]);
    let premise = k.app(c.le, &[zx, zy]);
    let expected_cancel = imp(&mut k, premise, xy);
    assert_prop!(
        k,
        k.ax_le_plus_cancel_left(x, y, z).unwrap(),
        expected_cancel
    );
}
