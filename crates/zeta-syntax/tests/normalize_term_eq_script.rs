use zeta_core::Kernel;
use zeta_syntax::{execute, parse_script, rules};

#[test]
fn script_term_eq_emits_primitive_trace_and_supports_function_terms() {
    let source = "eq = normalize_term_eq((succ I))\ncheck (((succ I) succ =) )\n";
    let script = parse_script(source).unwrap();
    let mut kernel = Kernel::new();
    let execution = execute(&script, &mut kernel).unwrap();
    assert!(execution.conclusion.is_closed());
    assert_eq!(kernel.rpn(execution.conclusion.prop()), "((succ I) succ =)");
    assert_eq!(
        execution
            .steps
            .iter()
            .map(|s| s.rule.as_str())
            .collect::<Vec<_>>(),
        vec!["ax_eq_refl", "ax_I", "rewrite_at"]
    );
    assert!(execution.steps.iter().all(|s| s.hypotheses.is_empty()));
    assert!(rules::is_macro("normalize_term_eq"));
}

#[test]
fn script_term_eq_rejects_wrong_arity_and_ill_sorted_term() {
    assert!(parse_script("x = normalize_term_eq()\n").is_err());
    let script = parse_script("x = normalize_term_eq((0 0))\n").unwrap();
    let mut kernel = Kernel::new();
    assert!(execute(&script, &mut kernel).is_err());
}
