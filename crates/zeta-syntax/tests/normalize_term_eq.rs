use zeta_core::Kernel;
use zeta_syntax::macros::normalize_term_eq;

fn sides(k: &Kernel, prop: zeta_core::TermId) -> (zeta_core::TermId, zeta_core::TermId) {
    let (head, args) = k.as_app(prop).unwrap();
    assert_eq!(k.atom_name(head), "=");
    (args[0], args[1])
}

#[test]
fn normalizes_function_and_underapplied_terms_without_eta() {
    let mut k = Kernel::new();
    let c = k.consts();
    // I succ is a function-valued redex; equality must retain the original lhs.
    let source = k.app(c.comb_i, &[c.succ]);
    let result = normalize_term_eq(&mut k, source, 1).unwrap();
    assert_eq!(sides(&k, result.result().prop()), (source, c.succ));
    assert!(result.result().is_closed());
    assert_eq!(
        result.calls.iter().map(|c| c.rule).collect::<Vec<_>>(),
        vec!["ax_eq_refl", "ax_I", "rewrite_at"]
    );
    // B succ is underapplied and is not expanded using eta.
    let partial = k.app(c.comb_b, &[c.succ]);
    let result = normalize_term_eq(&mut k, partial, 0).unwrap();
    assert_eq!(sides(&k, result.result().prop()), (partial, partial));
    assert_eq!(result.calls.len(), 1);
}

#[test]
fn normalizes_extra_spine_and_nested_redexes() {
    let mut k = Kernel::new();
    let c = k.consts();
    let inner = k.app(c.comb_i, &[c.zero]);
    let source = k.app(c.comb_i, &[c.succ, inner]);
    let expected = k.app(c.succ, &[c.zero]);
    let result = normalize_term_eq(&mut k, source, 2).unwrap();
    assert_eq!(sides(&k, result.result().prop()), (source, expected));
    assert!(result.calls.iter().any(|step| step.rule == "congr"));
    assert!(result.calls.iter().all(|step| step.thm.is_closed()));
}

#[test]
fn reduction_limit_fails_and_exact_limit_succeeds() {
    let mut k = Kernel::new();
    let c = k.consts();
    let inner = k.app(c.comb_i, &[c.zero]);
    let source = k.app(c.comb_i, &[inner]);
    assert!(normalize_term_eq(&mut k, source, 1)
        .unwrap_err()
        .contains("exceeded 1"));
    let result = normalize_term_eq(&mut k, source, 2).unwrap();
    assert_eq!(sides(&k, result.result().prop()), (source, c.zero));
}
