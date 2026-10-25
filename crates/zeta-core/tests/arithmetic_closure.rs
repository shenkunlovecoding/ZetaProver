use zeta_core::Kernel;

#[test]
fn plus_closure_has_the_expected_hilbert_shape() {
    let mut k = Kernel::new();
    let x = k.atom("x");
    let y = k.atom("y");
    let theorem = k.ax_natp_plus(x, y).expect("natp plus");
    assert!(theorem.is_closed());
    assert_eq!(
        k.rpn(theorem.prop()),
        "((x natp) ((y natp) ((x y +) natp) →) →)"
    );
}
