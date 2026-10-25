use zeta_core::{ErrorKind, Kernel};

#[test]
fn successor_nonzero_is_a_closed_negation() {
    let mut k = Kernel::new();
    let theorem = k.ax_succ_ne_zero().expect("successor nonzero");
    assert!(theorem.is_closed());
    assert_eq!(k.rpn(theorem.prop()), "(((0 succ) 0 =) False →)");
}

#[test]
fn successor_injectivity_is_polymorphic_over_naturals() {
    let mut k = Kernel::new();
    let x = k.atom("x");
    let y = k.atom("y");
    let theorem = k.ax_succ_injective(x, y).expect("injectivity");
    assert!(theorem.is_closed());
    assert_eq!(k.rpn(theorem.prop()), "(((x succ) (y succ) =) (x y =) →)");
}

#[test]
fn separation_axioms_reject_non_natural_arguments_without_binding_them() {
    let mut k = Kernel::new();
    let p = k.atom("p");
    let proposition = k.app(k.consts().natp, &[p]);
    let zero = k.consts().zero;
    let err = k.ax_succ_injective(proposition, zero).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::IllSorted);
    let hypothesis = k.assume(p).expect("failed check must roll back p sort");
    assert!(!hypothesis.is_closed());
}
