//! The single classical axiom: excluded middle `p ∨ ¬p`.
//!
//! The kernel only checks the shape; the *policy* that a script must declare
//! `classical` before using it lives in the untrusted executor, so a
//! constructive file cannot silently become classical.  The axiom itself is
//! sound under the two-valued reading of `Prop`.

use zeta_core::{ErrorKind, Kernel};

#[test]
fn excluded_middle_has_the_expected_shape() {
    let mut k = Kernel::new();
    let p = k.atom("p");
    let lem = k.ax_lem(p).unwrap();
    assert!(lem.is_closed());
    assert_eq!(k.rpn(lem.prop()), "(p (p False →) ∨)");

    // Instantiating at a proposition keeps the same shape.
    let c = k.consts();
    let proposition = k.app(c.natp, &[c.zero]);
    let instance = k.ax_lem(proposition).unwrap();
    assert_eq!(k.rpn(instance.prop()), "((0 natp) ((0 natp) False →) ∨)");
}

#[test]
fn excluded_middle_requires_a_proposition() {
    let mut k = Kernel::new();
    let c = k.consts();

    // `0` is a Nat, and `∨` needs propositions.
    assert_eq!(k.ax_lem(c.zero).unwrap_err().kind(), ErrorKind::IllSorted);
    // A function-typed term is rejected as well.
    assert_eq!(k.ax_lem(c.succ).unwrap_err().kind(), ErrorKind::IllSorted);
}
