use zeta_core::Kernel;

#[test]
fn conjunction_schemas_have_expected_shapes_and_are_closed() {
    let mut k = Kernel::new();
    let p = k.atom("p");
    let q = k.atom("q");
    let intro = k.ax_and_intro(p, q).unwrap();
    let left = k.ax_and_left(p, q).unwrap();
    let right = k.ax_and_right(p, q).unwrap();
    assert_eq!(k.rpn(intro.prop()), "(p (q (p q ∧) →) →)");
    assert_eq!(k.rpn(left.prop()), "((p q ∧) p →)");
    assert_eq!(k.rpn(right.prop()), "((p q ∧) q →)");
    assert!(intro.is_closed() && left.is_closed() && right.is_closed());
}

#[test]
fn conjunction_rejects_non_prop_and_rolls_back_parameter_sorts() {
    let mut k = Kernel::new();
    let c = k.consts();
    let x = k.atom("x");
    assert!(k.ax_and_intro(x, c.zero).is_err());
    // Failed axiom checking must not pin x to Prop.
    let natp_x = k.app(c.natp, &[x]);
    assert!(k.assume(natp_x).is_ok());
    assert!(k.ax_and_left(c.zero, c.falsity).is_err());
    assert!(k.ax_and_right(c.falsity, c.zero).is_err());
}
