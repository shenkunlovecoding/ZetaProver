use zeta_core::{ErrorKind, Kernel};

#[test]
fn contradiction_preserves_both_hypotheses_until_discharged() {
    let mut k = Kernel::new();
    let p = k.atom("P");
    let q = k.atom("Q");
    let falsity = k.consts().falsity;
    let not_p = k.app(k.consts().imp, &[p, falsity]);
    let hp = k.assume(p).unwrap();
    let hn = k.assume(not_p).unwrap();
    let contradiction = k.mp(&hp, &hn).unwrap();
    assert_eq!(contradiction.prop(), falsity);
    assert_eq!(k.hypotheses(&contradiction).unwrap().len(), 2);
    let explosion = k.ax_false_elim(q).unwrap();
    assert!(explosion.is_closed());
    let result = k.mp(&contradiction, &explosion).unwrap();
    assert_eq!(k.hypotheses(&result).unwrap().len(), 2);
    assert_eq!(
        k.close(&result).unwrap_err().kind(),
        ErrorKind::OpenDerivation
    );
    let inner = k.deduct(&result, not_p).unwrap();
    assert!(!inner.is_closed());
    let closed = k.deduct(&inner, p).unwrap();
    assert!(k.close(&closed).unwrap().is_closed());
}

#[test]
fn falsity_is_reserved_and_not_a_natural_or_function() {
    let mut k = Kernel::new();
    let c = k.consts();
    assert_eq!(
        k.ax_false_elim(c.zero).unwrap_err().kind(),
        ErrorKind::IllSorted
    );
    let bad = k.app(c.natp, &[c.falsity]);
    assert_eq!(k.assume(bad).unwrap_err().kind(), ErrorKind::IllSorted);
    let bad = k.app(c.falsity, &[c.zero]);
    assert_eq!(k.assume(bad).unwrap_err().kind(), ErrorKind::IllSorted);
    let pred = k.app(c.comb_k, &[c.falsity]);
    let instance = k.app(pred, &[c.falsity]);
    let h = k.assume(instance).unwrap();
    assert_eq!(
        k.forall_intro(pred, c.falsity, &h).unwrap_err().kind(),
        ErrorKind::NotAParameter
    );
}

#[test]
fn failed_explosion_rolls_back_parameter_sort_constraints() {
    let mut k = Kernel::new();
    let c = k.consts();
    let x = k.atom("x");
    let nx = k.app(c.natp, &[x]);
    let bad = k.app(c.plus, &[nx, c.zero]);
    assert_eq!(
        k.ax_false_elim(bad).unwrap_err().kind(),
        ErrorKind::IllSorted
    );
    // The failed check must not leave x pinned to Nat.
    assert!(k.assume(x).is_ok());
    assert!(k.ax_false_elim(x).is_ok());
}
