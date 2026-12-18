//! End-to-end tests for the bundled example proof scripts.

use std::path::Path;
use zeta_core::{Kernel, Theory};

use zeta_syntax::{execute, execute_with_base, parse_script, Execution};

const PLUS_0_0: &str = include_str!("../../../examples/plus_0_0.zp");
const ONE_PLUS_0: &str = include_str!("../../../examples/one_plus_0.zp");
const UNIVERSAL_IDENTITY: &str = include_str!("../../../examples/universal_identity.zp");
const PLUS_ZERO_UNIVERSAL: &str = include_str!("../../../examples/plus_zero_universal.zp");
const PLUS_ZERO_UNIVERSAL_PRIMITIVE: &str =
    include_str!("../../../examples/plus_zero_universal_primitive.zp");
const ZERO_PLUS_UNIVERSAL: &str = include_str!("../../../examples/zero_plus_universal.zp");
const ZERO_PLUS_UNIVERSAL_SHORT: &str =
    include_str!("../../../examples/zero_plus_universal_short.zp");
const IMPORTED_ZERO: &str = include_str!("../../../examples/imported_zero.zp");
const SUCC_SEPARATION: &str = include_str!("../../../examples/succ_separation.zp");
const LIBRARY_MULTI: &str = include_str!("../../../examples/library_multi.zp");
const LIBRARY_USE: &str = include_str!("../../../examples/library_use.zp");
const LIBRARY_PARAM: &str = include_str!("../../../examples/library_param.zp");
const LIBRARY_PARAM_USE: &str = include_str!("../../../examples/library_param_use.zp");
const SUCC_CANCEL_IMPORTED: &str = include_str!("../../../examples/succ_cancel_imported.zp");
const COMPOUND_PLUS_ZERO: &str = include_str!("../../../examples/compound_plus_zero.zp");
const COMPOUND_LEFT_ZERO: &str = include_str!("../../../examples/compound_left_zero_congr.zp");
const PLUS_ASSOC_ZERO: &str = include_str!("../../../examples/plus_assoc_zero.zp");
const PLUS_ASSOC_SUCC: &str = include_str!("../../../examples/plus_assoc_succ.zp");
const IMPORTED_PLUS_ASSOC_ZERO: &str =
    include_str!("../../../examples/imported_plus_assoc_zero.zp");
const IMPORTED_PLUS_ASSOC_SUCC: &str =
    include_str!("../../../examples/imported_plus_assoc_succ.zp");
const PLUS_ASSOC_COMPONENTS: &str = include_str!("../../../examples/plus_assoc_components.zp");
const PLUS_ASSOC_INDUCT_C: &str = include_str!("../../../examples/plus_assoc_induct_c.zp");
const PLUS_ASSOC_UNIVERSAL: &str = include_str!("../../../examples/plus_assoc_universal.zp");
const PLUS_ASSOC_INSTANTIATED: &str = include_str!("../../../examples/plus_assoc_instantiated.zp");
const EXISTS_ZERO: &str = include_str!("../../../examples/exists_zero.zp");
const EXISTS_ELIM: &str = include_str!("../../../examples/exists_elim.zp");
const IFF_INTRO: &str = include_str!("../../../examples/iff_intro.zp");
const ORDER_BASICS: &str = include_str!("../../../examples/order_basics.zp");
const ORDER_SUGAR: &str = include_str!("../../../examples/order_sugar.zp");
const SUB_BASICS: &str = include_str!("../../../examples/sub_basics.zp");
const OR_BASICS: &str = include_str!("../../../examples/or_basics.zp");
const LEFT_SUCC_PLUS: &str = include_str!("../../../examples/left_succ_plus.zp");
const LE_SELF_PLUS: &str = include_str!("../../../examples/le_self_plus.zp");
const NAT_CASES: &str = include_str!("../../../examples/nat_cases.zp");
const SUB_SELF: &str = include_str!("../../../examples/sub_self.zp");
const SUB_ADD: &str = include_str!("../../../examples/sub_add.zp");
const LE_EXISTS_ADD: &str = include_str!("../../../examples/le_exists_add.zp");
const PLUS_EQ_LE: &str = include_str!("../../../examples/plus_eq_le.zp");
const ORDER_MORE: &str = include_str!("../../../examples/order_more.zp");
const MUL_ONE: &str = include_str!("../../../examples/mul_one.zp");
const MUL_TWO: &str = include_str!("../../../examples/mul_two.zp");
const ZERO_MUL: &str = include_str!("../../../examples/zero_mul.zp");
const CLASSICAL_DNE: &str = include_str!("../../../examples/classical_dne.zp");
const CLASSICAL_USE: &str = include_str!("../../../examples/classical_use.zp");
const DIVREM_EXISTS_COMPOUND: &str =
    include_str!("../../../examples/library/divrem_exists_compound.zp");
const POINT_FREE_HELPERS: &str = include_str!("../../../examples/point_free_helpers.zp");

fn run(source: &str) -> (Kernel, Execution) {
    let script = parse_script(source).expect("script parses");
    let mut kernel = Kernel::new();
    let execution = if source.contains("import ") {
        let base = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
        execute_with_base(&script, &mut kernel, &base).expect("script checks")
    } else {
        execute(&script, &mut kernel).expect("script checks")
    };
    (kernel, execution)
}

fn trace(kernel: &Kernel, execution: &Execution) -> Vec<(String, String)> {
    execution
        .steps
        .iter()
        .map(|step| (step.rule.clone(), kernel.rpn(step.prop)))
        .collect()
}

#[test]
fn checks_zero_plus_zero() {
    let (kernel, execution) = run(PLUS_0_0);

    assert_eq!(execution.steps.len(), 13);
    assert_eq!(kernel.rpn(execution.conclusion.prop()), "((0 0 +) 0 =)");
    assert_eq!(
        zeta_syntax::pretty(&kernel, execution.conclusion.prop()),
        "((0 + 0) = 0)"
    );
}

#[test]
fn checks_one_plus_zero() {
    let (kernel, execution) = run(ONE_PLUS_0);

    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "(((0 succ) 0 +) (0 succ) =)"
    );
}

#[test]
fn checks_the_universal_identity() {
    let (kernel, execution) = run(UNIVERSAL_IDENTITY);

    assert_eq!(execution.steps.len(), 8);
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "((→ natp natp Φ) ∀)"
    );
    assert_eq!(
        zeta_syntax::pretty(&kernel, execution.conclusion.prop()),
        "∀n. (natp(n) → natp(n))"
    );
    // The trace really does go through the unfolded instance.
    let props: Vec<String> = execution
        .steps
        .iter()
        .map(|step| kernel.rpn(step.prop))
        .collect();
    assert!(props.contains(&"((x natp) (x natp) →)".to_owned()));
    assert!(props.contains(&"(→ natp natp x Φ)".to_owned()));
}

#[test]
fn checks_the_universal_plus_zero() {
    let (kernel, execution) = run(PLUS_ZERO_UNIVERSAL);

    assert_eq!(execution.steps.len(), 21);
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "((→ natp (= (+ 0 C) I Φ) Φ) ∀)"
    );
    assert_eq!(
        zeta_syntax::pretty(&kernel, execution.conclusion.prop()),
        "∀n. (natp(n) → ((n + 0) = n))"
    );
    let props: Vec<String> = execution
        .steps
        .iter()
        .map(|step| kernel.rpn(step.prop))
        .collect();
    assert!(props.contains(&"((x natp) ((x 0 +) x =) →)".to_owned()));
}

#[test]
fn checks_the_universal_zero_plus() {
    let (kernel, execution) = run(ZERO_PLUS_UNIVERSAL);

    assert_eq!(execution.steps.len(), 52);
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "((→ natp (= (0 +) I Φ) Φ) ∀)"
    );
    assert_eq!(
        zeta_syntax::pretty(&kernel, execution.conclusion.prop()),
        "∀n. (natp(n) → ((0 + n) = n))"
    );

    // The induction hypothesis and the successor recursion are both present.
    let props: Vec<String> = execution
        .steps
        .iter()
        .map(|step| kernel.rpn(step.prop))
        .collect();
    assert!(props.contains(&"((0 x +) x =)".to_owned()));
    assert!(props.contains(&"((0 (x succ) +) ((0 x +) succ) =)".to_owned()));
    assert!(props.contains(&"((0 (x succ) +) (x succ) =)".to_owned()));

    // Open steps exist exactly where the proof uses assumptions.
    let open: Vec<&str> = execution
        .steps
        .iter()
        .filter(|step| !step.hypotheses.is_empty())
        .map(|step| step.name.as_str())
        .collect();
    assert!(open.contains(&"h_natp"));
    assert!(open.contains(&"h_ih"));
    assert!(open.contains(&"step_body_thm"));
    assert!(!open.contains(&"step_at_x"));
    assert!(!open.contains(&"goal"));
}

#[test]
fn check_accepts_nested_quantifier_normal_forms() {
    let script = parse_script(DIVREM_EXISTS_COMPOUND).expect("client parses");
    let base = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/library");
    let execution = execute_with_base(&script, &mut Kernel::new(), &base)
        .expect("nested quantified client check matches");
    assert!(execution.conclusion.is_closed());
}

#[test]
fn check_does_not_capture_term_aliases_under_nested_lambdas() {
    let source = "
        term q = (x natp)
        h = assume($q)
        id = deduct(@h, $q)
        all_x = generalize(x, @id)
        all_y = generalize(y, @all_x)
        check (λy. ((λx. ($q $q →)) ∀) ∀)
    ";
    let script = parse_script(source).expect("alias target parses");
    let err = execute(&script, &mut Kernel::new()).expect_err("free aliases are not captured");
    assert!(err.message.contains("check failed"), "{err}");
}

#[test]
fn check_rejects_a_nested_quantifier_body_mismatch() {
    let source = "
        eq = ax_eq_refl((a b +))
        h_b = assume((b natp))
        weak_b = weaken(@eq, (b natp))
        body_b = mp(@h_b, @weak_b)
        close_b = deduct(@body_b, (b natp))
        all_b = generalize(b, @close_b)
        h_a = assume((a natp))
        weak_a = weaken(@all_b, (a natp))
        body_a = mp(@h_a, @weak_a)
        close_a = deduct(@body_a, (a natp))
        all_a = generalize(a, @close_a)
        check (λa. ((a natp) ((λb. ((b natp) ((a b +) 0 =) →)) ∀) →) ∀)
    ";
    let script = parse_script(source).expect("near-miss script parses");
    let err = execute(&script, &mut Kernel::new()).expect_err("wrong inner body is rejected");
    assert!(err.message.contains("check failed"), "{err}");
}

#[test]
fn fold_pred_handles_a_prefix_redex_with_extra_arguments() {
    // `I natp` is a redex, and `I natp 0` is a flat spine with an extra
    // argument.  The normalizer must reduce the prefix and then keep the
    // extra argument, not treat `I natp 0` as a normal form.
    let source = "
term p = λx. (x (natp I))
h = ax_natp_0()
goal = fold_pred(@h, $p, 0)
check (0 $p)
";
    let (kernel, execution) = run(source);
    assert_eq!(kernel.rpn(execution.conclusion.prop()), "(natp 0 I)");
    assert!(execution.conclusion.is_closed());
    let rules: Vec<&str> = execution
        .steps
        .iter()
        .map(|step| step.rule.as_str())
        .collect();
    assert!(rules.contains(&"ax_I"));
    assert!(rules.contains(&"congr"));
}

#[test]
fn eta_does_not_erase_an_ill_typed_application() {
    let source = "
term p = λx. (x 0)
proof = ax_eq_refl(0)
check ($p 0 =)
";
    let script = parse_script(source).expect("script parses");
    let mut kernel = Kernel::new();
    let err = execute(&script, &mut kernel).expect_err("0 is not a function");
    assert!(err.message.contains("ill-sorted"), "{err}");
    assert!(err.message.contains("(0 I B)"), "{err}");
}

#[test]
fn congr_applies_an_equation_to_an_extra_argument() {
    let source = "
term i_natp_x = (natp x I)
term natp_x = (x natp)
i_eq = ax_I(natp)
c = congr(@i_eq, x)
check (($i_natp_x $natp_x =))
";
    let (kernel, execution) = run(source);
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "((natp x I) (x natp) =)"
    );
}

#[test]
fn checks_the_lambda_and_macro_version_of_zero_plus() {
    let (kernel, execution) = run(ZERO_PLUS_UNIVERSAL_SHORT);

    assert_eq!(execution.steps.len(), 47);
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "((→ natp (= (0 +) I Φ) Φ) ∀)"
    );
    assert_eq!(
        zeta_syntax::pretty(&kernel, execution.conclusion.prop()),
        "∀n. (natp(n) → ((0 + n) = n))"
    );

    // The lambda elaborator and the macros are both exercised.
    let props: Vec<String> = execution
        .steps
        .iter()
        .map(|step| kernel.rpn(step.prop))
        .collect();
    assert!(props.contains(&"((0 x +) x =)".to_owned()));
    assert!(props.contains(&"((0 (x succ) +) (x succ) =)".to_owned()));
    assert!(props.contains(&"((0 0 +) 0 =)".to_owned()));
    assert!(execution.conclusion.is_closed());
}

#[test]
fn lambda_and_primitive_m3_prove_the_same_theorem() {
    let (primitive_kernel, primitive_execution) = run(ZERO_PLUS_UNIVERSAL);
    let (short_kernel, short_execution) = run(ZERO_PLUS_UNIVERSAL_SHORT);
    assert_eq!(
        primitive_kernel.rpn(primitive_execution.conclusion.prop()),
        short_kernel.rpn(short_execution.conclusion.prop())
    );
}

#[test]
fn nat_ind_macro_expands_to_the_primitive_induction() {
    let primitive = ZERO_PLUS_UNIVERSAL;
    let with_macro = primitive.replace(
        "ind = ax_nat_ind($p)\nafter_base = mp(@base, @ind)                 # ⊢ step → ∀n. natp n → p n\ngoal = mp(@step, @after_base)                # ⊢ ∀n. natp n → p n",
        "goal = nat_ind($p, @base, @step)             # macro: ax_nat_ind + mp + mp",
    );
    assert_ne!(primitive, with_macro, "the macro replacement must apply");

    let (primitive_kernel, primitive_execution) = run(primitive);
    let (macro_kernel, macro_execution) = run(&with_macro);
    assert_eq!(
        trace(&primitive_kernel, &primitive_execution),
        trace(&macro_kernel, &macro_execution),
        "nat_ind must expand to exactly the primitive induction steps"
    );
}

#[test]
fn a_proof_ending_with_an_open_derivation_is_rejected() {
    let source = "
term p = (0 natp)
h = assume($p)
check $p
";
    let script = parse_script(source).expect("script parses");
    let mut kernel = Kernel::new();
    let err = execute(&script, &mut kernel).expect_err("open derivation");
    assert!(err.message.contains("not closed"), "{err}");
    assert_eq!(err.completed, 1);
}

#[test]
fn an_abandoned_open_step_does_not_poison_a_closed_final_step() {
    let source = "
term p = (0 natp)
h = assume($p)
closed = ax_natp_0()
check (0 natp)
";
    let (kernel, execution) = run(source);
    assert_eq!(kernel.rpn(execution.conclusion.prop()), "(0 natp)");
    assert!(execution.conclusion.is_closed());
    // The unused open step is still recorded in the trace.
    assert_eq!(execution.steps[0].name, "h");
    assert!(!execution.steps[0].hypotheses.is_empty());
}

#[test]
fn assume_and_deduct_round_trip() {
    let source = "
term p = (0 natp)
term q = ((0 succ) natp)
h = assume($p)
imp = ax_eq_refl($p)
iff = ax_iff_left($p, $p)
id = mp(@imp, @iff)
closed = deduct(@h, $p)
check (($p $p →))
";
    let (kernel, execution) = run(source);
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "((0 natp) (0 natp) →)"
    );
    assert!(execution.conclusion.is_closed());
}

#[test]
fn deduct_rejects_a_hypothesis_that_was_not_assumed() {
    let source = "
term p = (0 natp)
term q = ((0 succ) natp)
h = assume($p)
bad = deduct(@h, $q)
";
    let script = parse_script(source).expect("script parses");
    let mut kernel = Kernel::new();
    let err = execute(&script, &mut kernel).expect_err("not a hypothesis");
    assert!(
        err.message.contains("not an undischarged hypothesis"),
        "{err}"
    );
}

#[test]
fn forall_intro_rejects_an_eigenparameter_in_an_open_hypothesis() {
    let source = "
term natp_x = (x natp)
h = assume($natp_x)
bad = forall_intro(natp, x, @h)
";
    let script = parse_script(source).expect("script parses");
    let mut kernel = Kernel::new();
    let err = execute(&script, &mut kernel).expect_err("hypothesis freshness");
    assert!(err.message.contains("undischarged hypothesis"), "{err}");
}

#[test]
fn generalize_as_matches_fold_and_forall_intro_trace() {
    let macro_source = "
        term p = λn. ((n natp) ((n 0 +) n =) →)
        plus0 = ax_plus_0()
        px = inst(@plus0, x)
        result = generalize_as($p, x, @px)
        check ($p ∀)
    ";
    let primitive_source = "
        term p = λn. ((n natp) ((n 0 +) n =) →)
        plus0 = ax_plus_0()
        px = inst(@plus0, x)
        folded = fold_pred(@px, $p, x)
        result = forall_intro($p, x, @folded)
        check ($p ∀)
    ";
    let (macro_kernel, macro_execution) = run(macro_source);
    let (primitive_kernel, primitive_execution) = run(primitive_source);
    assert_eq!(
        trace(&macro_kernel, &macro_execution),
        trace(&primitive_kernel, &primitive_execution),
        "generalize_as must expand exactly to fold_pred + forall_intro"
    );
    assert!(macro_execution.proof_dag.is_some());
}

#[test]
fn guarded_exists_helpers_match_the_primitive_trace() {
    let macro_source = "
        zero = ax_natp_0()
        ex = exists_intro(natp, 0, @zero)
        witness = assume_exists(@ex, x)
        identity = deduct_hyp(@witness, @witness)
        zero_again = ax_natp_0()
        body = weaken(@zero_again, (x natp))
        body_unfold = unfold_exists(@body, @ex, x)
        result = ex_elim_infer(x, (0 natp), @ex, @body_unfold)
        check (0 natp)
    ";
    let primitive_source = "
        zero = ax_natp_0()
        folded = fold_pred(@zero, natp, 0)
        intro = ax_ex_intro(natp, 0)
        ex = mp(@folded, @intro)
        witness = assume((x natp))
        identity = deduct(@witness, (x natp))
        zero_again = ax_natp_0()
        body = weaken(@zero_again, (x natp))
        body_unfold = unfold_pred(@body, natp, x)
        result = ex_elim(natp, x, (0 natp), @ex, @body_unfold)
        check (0 natp)
    ";
    let (macro_kernel, macro_execution) = run(macro_source);
    let (primitive_kernel, primitive_execution) = run(primitive_source);
    assert_eq!(
        trace(&macro_kernel, &macro_execution),
        trace(&primitive_kernel, &primitive_execution),
        "existential helpers must expand to the explicit primitive sequence"
    );
    assert!(macro_execution.proof_dag.is_some());
}

#[test]
fn macro_and_primitive_proofs_have_identical_traces() {
    let (macro_kernel, macro_execution) = run(PLUS_ZERO_UNIVERSAL);
    let (primitive_kernel, primitive_execution) = run(PLUS_ZERO_UNIVERSAL_PRIMITIVE);

    assert_eq!(
        trace(&macro_kernel, &macro_execution),
        trace(&primitive_kernel, &primitive_execution),
        "macros must expand to exactly the primitive proof"
    );
    assert_eq!(
        macro_kernel.rpn(macro_execution.conclusion.prop()),
        primitive_kernel.rpn(primitive_execution.conclusion.prop())
    );
}

#[test]
fn check_directive_rejects_a_different_conclusion() {
    let source = "
term zero = 0
a = ax_eq_refl($zero)
check ((0 0 +) 0 =)
";
    let script = parse_script(source).expect("script parses");
    let mut kernel = Kernel::new();
    let err = execute(&script, &mut kernel).expect_err("check must fail");
    assert!(err.message.contains("check failed"), "{err}");
}

#[test]
fn ill_sorted_universal_instantiation_is_rejected() {
    // natp (natp 0) is a proposition where a Nat is required.
    let source = "
bad = ax_eq_refl(((0 natp) natp))
";
    let script = parse_script(source).expect("script parses");
    let mut kernel = Kernel::new();
    let err = execute(&script, &mut kernel).expect_err("ill-sorted axiom instance");
    assert!(err.message.contains("ill-sorted"), "{err}");
    assert_eq!(err.completed, 0);
    assert_eq!(err.step.as_deref(), Some("bad"));
}

#[test]
fn the_old_literal_m1_notation_is_ill_sorted() {
    // Earlier drafts wrote `(→ natp natp I Φ)`, which is
    // Φ(→, natp, natp, I): the fourth argument of Φ must be a Nat, but I is a
    // function.  This is why the checked M1 target is `((→ natp natp Φ) ∀)`.
    let source = "bad = ax_eq_refl((→ natp natp I Φ))";
    let script = parse_script(source).expect("script parses");
    let mut kernel = Kernel::new();
    let err = execute(&script, &mut kernel).expect_err("ill-sorted notation");
    assert!(err.message.contains("ill-sorted"), "{err}");
}

#[test]
fn succ_applied_to_a_proposition_is_rejected() {
    let source = "
bad = ax_eq_refl(((0 natp) succ))
";
    let script = parse_script(source).expect("script parses");
    let mut kernel = Kernel::new();
    let err = execute(&script, &mut kernel).expect_err("ill-sorted axiom instance");
    assert!(err.message.contains("ill-sorted"), "{err}");
}

#[test]
fn generalizing_over_the_constant_zero_is_rejected() {
    let source = "
natp0 = ax_natp_0()
bad = forall_intro(natp, 0, @natp0)
";
    let script = parse_script(source).expect("script parses");
    let mut kernel = Kernel::new();
    let err = execute(&script, &mut kernel).expect_err("reserved constant");
    assert!(err.message.contains("reserved constant"), "{err}");
    assert_eq!(err.completed, 1);
}

#[test]
fn generalizing_a_non_instance_is_rejected() {
    let source = "
natp0 = ax_natp_0()
bad = forall_intro(natp, x, @natp0)
";
    let script = parse_script(source).expect("script parses");
    let mut kernel = Kernel::new();
    let err = execute(&script, &mut kernel).expect_err("not an instance");
    assert!(err.message.contains("not the predicate"), "{err}");
}

#[test]
fn generalizing_over_a_parameter_occurring_in_the_predicate_is_rejected() {
    let source = "
i_x = ax_I(x)
bad = forall_intro(((x I) =), x, @i_x)
";
    // `I x = x` is `(= (I x)) x`, and the partial application `(= (I x))`
    // mentions x, so the eigenvariable condition fails.
    let script = parse_script(source).expect("script parses");
    let mut kernel = Kernel::new();
    let err = execute(&script, &mut kernel).expect_err("eigenvariable condition");
    assert!(err.message.contains("eigenparameter"), "{err}");
}

#[test]
fn unknown_rule_is_rejected_at_parse_time() {
    let source = "p = ax_magic(0)";
    let err = parse_script(source).expect_err("unknown rule");
    assert!(err.message.contains("unknown rule"), "{err}");
}

#[test]
fn unknown_step_reference_is_rejected_at_execution_time() {
    let source = "p = mp(@missing, @also_missing)";
    let script = parse_script(source).expect("syntax is fine");
    let mut kernel = Kernel::new();
    let err = execute(&script, &mut kernel).expect_err("unknown step");
    assert!(
        err.message.contains("unknown or not-yet-proved step"),
        "{err}"
    );
}

#[test]
fn rewrite_with_a_bad_path_is_rejected() {
    let source = "
term zero = 0
term sum = (0 0 +)
eq = ax_eq_refl($zero)
p = ax_eq_refl($sum)
bad = rewrite_at(@eq, @p, (0))
";
    let script = parse_script(source).expect("script parses");
    let mut kernel = Kernel::new();
    let err = execute(&script, &mut kernel).expect_err("path mismatch");
    assert!(err.to_string().contains("rewrite_at"), "{err}");
}

#[test]
fn duplicate_step_names_are_rejected() {
    let source = "
p = ax_natp_0()
p = ax_natp_0()
";
    let err = parse_script(source).expect_err("duplicate step");
    assert!(err.message.contains("duplicate step name"), "{err}");
}

#[test]
fn malformed_arity_is_rejected() {
    let source = "p = ax_Phi(→, natp)";
    let err = parse_script(source).expect_err("bad arity");
    assert!(err.message.contains("expects 4 argument"), "{err}");
}

#[test]
fn rewrite_then_mp_macro_expands_to_the_primitive_proof() {
    // premise: natp (I 0); equation I 0 = 0; implication natp 0 → natp 0.
    let macro_source = "
term i_z = (0 I)
term natp_z = (0 natp)
term natp_iz = ($i_z natp)
i_eq = ax_I(0)
sym = ax_eq_sym($i_z, 0)
rev = mp(@i_eq, @sym)
natp0 = ax_natp_0()
premise = rewrite(@rev, @natp0)
refl = ax_eq_refl($natp_z)
iff = ax_iff_left($natp_z, $natp_z)
imp = mp(@refl, @iff)
result = rewrite_then_mp(@i_eq, @premise, @imp)
check (0 natp)
";
    let primitive_source = "
term i_z = (0 I)
term natp_z = (0 natp)
term natp_iz = ($i_z natp)
i_eq = ax_I(0)
sym = ax_eq_sym($i_z, 0)
rev = mp(@i_eq, @sym)
natp0 = ax_natp_0()
premise = rewrite(@rev, @natp0)
refl = ax_eq_refl($natp_z)
iff = ax_iff_left($natp_z, $natp_z)
imp = mp(@refl, @iff)
rewritten = rewrite(@i_eq, @premise)
result = mp(@rewritten, @imp)
check (0 natp)
";
    let (macro_kernel, macro_execution) = run(macro_source);
    let (primitive_kernel, primitive_execution) = run(primitive_source);
    assert_eq!(
        trace(&macro_kernel, &macro_execution),
        trace(&primitive_kernel, &primitive_execution)
    );
}

#[test]
fn checks_existential_introduction_and_elimination() {
    let (kernel, execution) = run(EXISTS_ZERO);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        zeta_syntax::pretty(&kernel, execution.conclusion.prop()),
        "∃n. (n = 0)"
    );
    assert!(execution.steps.iter().any(|s| s.rule == "ax_ex_intro"));

    let (kernel, execution) = run(EXISTS_ELIM);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        zeta_syntax::pretty(&kernel, execution.conclusion.prop()),
        "(∃n. (n = 0) → ∃n. (0 = n))"
    );
    assert!(execution.steps.iter().any(|s| s.rule == "ex_elim"));
    assert!(execution.steps.iter().any(|s| s.rule == "assume"));
    assert!(execution.steps.iter().any(|s| s.rule == "deduct"));
}

#[test]
fn checks_iff_introduction() {
    let (kernel, execution) = run(IFF_INTRO);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        zeta_syntax::pretty(&kernel, execution.conclusion.prop()),
        "(natp(0) = natp(I(0)))"
    );
    assert!(execution.steps.iter().any(|s| s.rule == "ax_iff_intro"));
    assert!(execution.steps.iter().filter(|s| s.rule == "mp").count() >= 2);
    assert_eq!(execution.steps.last().unwrap().rule, "mp");
}

#[test]
fn checks_order_basics_and_surface_sugar() {
    let (kernel, execution) = run(ORDER_BASICS);
    assert!(execution.conclusion.is_closed());
    assert_eq!(kernel.rpn(execution.conclusion.prop()), "(x (x succ) <)");
    assert!(execution.steps.iter().any(|s| s.rule == "ax_le_succ_lt"));

    let (kernel, execution) = run(ORDER_SUGAR);
    assert!(execution.conclusion.is_closed());
    // `(1 0 ≥)` is elaborated as the primitive `0 ≤ 1`.
    assert_eq!(kernel.rpn(execution.conclusion.prop()), "(0 (0 succ) ≤)");
}

#[test]
fn checks_the_truncated_subtraction_and_order_library() {
    let (kernel, execution) = run(SUB_BASICS);
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "(((a succ) (b succ) -) (a b -) =)"
    );

    let (kernel, execution) = run(OR_BASICS);
    assert_eq!(
        zeta_syntax::pretty(&kernel, execution.conclusion.prop()),
        "(natp(succ(0)) → (natp(0) → (natp(0) ∨ natp(succ(0)))))"
    );

    let (kernel, execution) = run(LEFT_SUCC_PLUS);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        zeta_syntax::pretty(&kernel, execution.conclusion.prop()),
        "∀n. (natp(n) → ∀m. (natp(m) → ((succ(n) + m) = succ((n + m)))))"
    );

    let (kernel, execution) = run(LE_SELF_PLUS);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        zeta_syntax::pretty(&kernel, execution.conclusion.prop()),
        "∀n. (natp(n) → ∀m. (natp(m) → (n ≤ (n + m))))"
    );

    let (kernel, execution) = run(NAT_CASES);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        zeta_syntax::pretty(&kernel, execution.conclusion.prop()),
        "∀n. (natp(n) → ((n = 0) ∨ ∃m. (n = succ(m))))"
    );

    let (kernel, execution) = run(SUB_SELF);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        zeta_syntax::pretty(&kernel, execution.conclusion.prop()),
        "∀n. (natp(n) → ((n - n) = 0))"
    );

    let (kernel, execution) = run(SUB_ADD);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        zeta_syntax::pretty(&kernel, execution.conclusion.prop()),
        "∀n. (natp(n) → ∀m. (natp(m) → ((m ≤ n) → ((m + (n - m)) = n))))"
    );

    let (kernel, execution) = run(LE_EXISTS_ADD);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        zeta_syntax::pretty(&kernel, execution.conclusion.prop()),
        "∀n. (natp(n) → ∀m. (natp(m) → ((n ≤ m) = ∃k. ((n + k) = m))))"
    );

    let (kernel, execution) = run(ORDER_MORE);
    assert_eq!(
        zeta_syntax::pretty(&kernel, execution.conclusion.prop()),
        "(((z + x) ≤ (z + y)) → (x ≤ y))"
    );

    let (kernel, execution) = run(PLUS_EQ_LE);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        zeta_syntax::pretty(&kernel, execution.conclusion.prop()),
        "(natp(a) → (natp(k) → (natp(b) → (((a + k) = b) → (a ≤ b)))))"
    );
}

#[test]
fn every_advertised_axiom_is_dispatchable() {
    use zeta_syntax::rules::{is_classical_axiom, AXIOMS};

    // Well-sorted sample arguments for each schema, so the sort gate accepts
    // the instances.  `x` is not used because a single atom would get four
    // incompatible sorts in `ax_Phi`.
    fn sample(name: &str) -> &'static str {
        match name {
            "ax_false_elim" => "(0 natp)",
            "ax_eq_refl" => "0",
            "ax_eq_sym" => "0, (0 succ)",
            "ax_eq_trans" => "0, (0 succ), ((0 succ) succ)",
            "ax_iff_left" | "ax_iff_right" | "ax_iff_intro" => "(0 natp), (0 natp)",
            "ax_imp_1" => "(0 natp), (0 natp)",
            "ax_I" => "0",
            "ax_K" => "0, (0 succ)",
            "ax_B" => "natp, succ, 0",
            "ax_C" => "+, 0, (0 succ)",
            "ax_S" => "+, I, 0",
            "ax_Phi" => "→, natp, natp, 0",
            "ax_natp_0" | "ax_natp_succ" | "ax_plus_0" => "",
            "ax_empty" => "",
            "ax_natp_plus" => "0, (0 succ)",
            "ax_plus_succ" => "0, (0 succ)",
            "ax_mul_0" => "0",
            "ax_mul_succ" | "ax_natp_mul" => "0, (0 succ)",
            "ax_lem" => "(0 natp)",
            "ax_succ_ne_zero" => "",
            "ax_succ_injective" => "0, (0 succ)",
            "ax_le_refl" | "ax_le_zero" | "ax_le_succ" | "ax_not_lt_zero" => "0",
            "ax_le_trans" => "0, (0 succ), ((0 succ) succ)",
            "ax_le_antisym" | "ax_le_succ_congr" | "ax_le_succ_reflect" | "ax_lt_le_succ"
            | "ax_le_succ_lt" => "0, (0 succ)",
            "ax_le_plus" | "ax_le_plus_cancel" | "ax_le_plus_left" | "ax_le_plus_cancel_left" => {
                "0, (0 succ), ((0 succ) succ)"
            }
            "ax_sub_0" | "ax_sub_zero" => "0",
            "ax_sub_succ" | "ax_natp_sub" => "0, (0 succ)",
            "ax_natp_succ_inv" => "0",
            "ax_natp_plus_inv" => "0, (0 succ)",
            "ax_and_intro" | "ax_and_left" | "ax_and_right" | "ax_or_intro_left"
            | "ax_or_intro_right" => "(0 natp), (0 natp)",
            "ax_or_elim" => "(0 natp), (0 natp), (0 natp)",
            "ax_nat_ind" => "(→ natp natp Φ)",
            "ax_forall_inst" => "(→ natp natp Φ), 0",
            "ax_ex_intro" => "(→ natp natp Φ), 0",
            "ax_ext" | "ax_pair" => "a, b",
            "ax_sep" => "a, (λx. (x a ∈))",
            "ax_repl" => "a, (λx. λy. (x y =))",
            "ax_union" | "ax_power" | "ax_foundation" => "a",
            "ax_infinity" => "",
            "ax_choice" => "a",
            other => panic!("no sample arguments for {other}"),
        }
    }

    for axiom in AXIOMS {
        let zfc_only = axiom.name == "ax_choice";
        let set_axiom = matches!(
            axiom.name,
            "ax_ext"
                | "ax_empty"
                | "ax_pair"
                | "ax_sep"
                | "ax_repl"
                | "ax_union"
                | "ax_power"
                | "ax_infinity"
                | "ax_foundation"
        );
        // Classical axioms are gated behind a top-of-file declaration.
        let prefix = if zfc_only {
            "theory zfc\n"
        } else if set_axiom {
            "theory zf\n"
        } else if is_classical_axiom(axiom.name) {
            "classical\n"
        } else {
            ""
        };
        let source = format!("{prefix}p = {}({})\n", axiom.name, sample(axiom.name));
        let script = parse_script(&source)
            .unwrap_or_else(|err| panic!("{}: parse failed: {err}", axiom.name));
        let mut kernel = if zfc_only {
            Kernel::with_theory(Theory::Zfc)
        } else if set_axiom {
            Kernel::with_theory(Theory::Zf)
        } else {
            Kernel::new()
        };
        execute(&script, &mut kernel)
            .unwrap_or_else(|err| panic!("{}: execution failed: {err}", axiom.name));
    }
}

#[test]
fn negation_examples_are_closed_and_have_primitive_traces() {
    let (kernel, execution) = run(include_str!("../../../examples/not_false.zp"));
    assert!(execution.conclusion.is_closed());
    assert_eq!(kernel.rpn(execution.conclusion.prop()), "(False False →)");
    assert_eq!(
        zeta_syntax::pretty(&kernel, execution.conclusion.prop()),
        "¬False"
    );
    let (kernel, execution) = run(include_str!("../../../examples/double_negation_intro.zp"));
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        execution
            .steps
            .iter()
            .map(|s| s.rule.as_str())
            .collect::<Vec<_>>(),
        ["assume", "assume", "mp", "deduct", "deduct"]
    );
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "((0 natp) (((0 natp) False →) False →) →)"
    );
    let primitive = "h = assume((0 natp))\nn = assume(((0 natp) False →))\nf = mp(@h, @n)\nd = deduct(@f, ((0 natp) False →))\nr = deduct(@d, (0 natp))";
    let (pk, pe) = run(primitive);
    assert_eq!(trace(&kernel, &execution), trace(&pk, &pe));
}

#[test]
fn negation_aliases_and_predicates_elaborate_and_normalize() {
    let source = "term not = ¬\nterm P = (0 natp)\nterm N = ($P $not)\nh = assume($N)\nr = deduct(@h, ($P False →))\ncheck ($N $N →)";
    run(source);
    // Applying bare negation to a predicate remains proof-producing through C.
    let source = "term N = (¬ natp B)\nh = assume(((x natp) ¬))\nf = fold_pred(@h, $N, x)\nu = unfold_pred(@f, $N, x)\nr = deduct(@u, (((x natp) False →)))\ncheck (((x natp) ¬) ((x natp) ¬) →)";
    run(source);
    let source = "term N = λn. ((n natp) ¬)\nh = assume(((x natp) ¬))\nf = fold_pred(@h, $N, x)\nu = unfold_pred(@f, $N, x)\nr = deduct(@u, ((x natp) ¬))";
    run(source);
}

#[test]
fn open_falsity_and_ill_sorted_negation_are_rejected() {
    for source in [
        "h = assume(False)",
        "h = assume((0 ¬))",
        "h = ax_false_elim(0)",
    ] {
        let script = parse_script(source).unwrap();
        assert!(execute(&script, &mut Kernel::new()).is_err(), "{source}");
    }
}

#[test]
fn double_reflexivity_uses_s_and_displays_a_universal_peano_formula() {
    let (k, e) = run(include_str!("../../../examples/double_reflexivity.zp"));
    assert!(e.conclusion.is_closed());
    assert_eq!(
        zeta_syntax::pretty(&k, e.conclusion.prop()),
        "∀n. ((n + n) = (n + n))"
    );
    assert!(e.steps.iter().any(|step| step.rule == "ax_S"));
    assert!(!k.rpn(e.conclusion.prop()).contains('#'));
}

#[test]
fn general_abstraction_handles_prop_function_and_nested_binders() {
    let cases = [
        "term p = λq. (q q →)\nh = assume(False)\nr = deduct(@h, False)\nf = fold_pred(@r, $p, False)",
        "term p = λf. ((0 f) (0 f) =)\nr = ax_eq_refl((0 succ))\nf = fold_pred(@r, $p, succ)",
        "term p = λf. λx. ((x f) (x f) =)\nterm q = (natp $p)\nr = ax_eq_refl((x natp))\nf = fold_pred(@r, $q, x)\ng = forall_intro($q, x, @f)",
        "term p = λf. λx. (x f)\nterm q = (natp $p)\nr = ax_natp_0()\nf = fold_pred(@r, $q, 0)",
    ];
    for source in cases {
        let (k, e) = run(source);
        assert!(e.conclusion.is_closed());
        assert!(!k.rpn(e.conclusion.prop()).contains('#'), "{source}");
    }
    let script = parse_script("term p = λf. (f f)\nr = ax_eq_refl((0 $p))").unwrap();
    assert!(execute(&script, &mut Kernel::new()).is_err());
}

#[test]
fn s_prefix_normalization_matches_its_primitive_trace_and_keeps_hypotheses() {
    let (k, e) = run("term p = (K I natp S)\nh = assume((x natp))\nf = fold_pred(@h, $p, x)\nu = unfold_pred(@f, $p, x)\nr = deduct(@u, (x natp))");
    let primitive = "
term p = (K I natp S)
h = assume((x natp))
s = ax_S(K, I, natp)
sx = congr(@s, x)
k = ax_K(natp, (natp I))
kx = congr(@k, x)
eq = rewrite_at(@kx, @sx, (1))
sym = ax_eq_sym((x $p), (x natp))
rev = mp(@eq, @sym)
f = rewrite(@rev, @h)
s2 = ax_S(K, I, natp)
sx2 = congr(@s2, x)
k2 = ax_K(natp, (natp I))
kx2 = congr(@k2, x)
eq2 = rewrite_at(@kx2, @sx2, (1))
u = rewrite(@eq2, @f)
r = deduct(@u, (x natp))
";
    let (pk, pe) = run(primitive);
    assert_eq!(trace(&k, &e), trace(&pk, &pe));
    let hypotheses = |kernel: &Kernel, execution: &Execution| {
        execution
            .steps
            .iter()
            .map(|s| {
                s.hypotheses
                    .iter()
                    .map(|h| kernel.rpn(*h))
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(hypotheses(&k, &e), hypotheses(&pk, &pe));
    assert_eq!(e.steps[e.steps.len() - 2].hypotheses.len(), 1);
    assert!(e.conclusion.is_closed());
    assert_eq!(k.rpn(e.conclusion.prop()), "((x natp) (x natp) →)");
}

#[test]
fn exfalso_macro_expands_to_elimination_and_mp() {
    let macro_source = "f = assume(False)\nr = exfalso(@f, (0 natp))\nresult = deduct(@r, False)";
    let primitive_source = "f = assume(False)\ne = ax_false_elim((0 natp))\nr = mp(@f, @e)\nresult = deduct(@r, False)";
    let (mk, me) = run(macro_source);
    let (pk, pe) = run(primitive_source);
    assert_eq!(trace(&mk, &me), trace(&pk, &pe));
    assert_eq!(mk.rpn(me.conclusion.prop()), "(False (0 natp) →)");
}

#[test]
fn deduct_mp_macro_expands_to_mp_and_deduct() {
    let macro_source = "h = assume(((0 succ) ((0 succ) succ) =))\ni = ax_succ_injective(0, (0 succ))\nr = deduct_mp(@h, @i, ((0 succ) ((0 succ) succ) =))";
    let primitive_source = "h = assume(((0 succ) ((0 succ) succ) =))\ni = ax_succ_injective(0, (0 succ))\nm = mp(@h, @i)\nr = deduct(@m, ((0 succ) ((0 succ) succ) =))";
    let (mk, me) = run(macro_source);
    let (pk, pe) = run(primitive_source);
    assert_eq!(trace(&mk, &me), trace(&pk, &pe));
    assert!(me.conclusion.is_closed());
}

#[test]
fn deduct2_macro_expands_to_two_deduct_steps() {
    let macro_source = "a = assume((a natp))\nb = assume((b natp))\np = ax_natp_plus(a, b)\none = mp(@a, @p)\nboth = mp(@b, @one)\nr = deduct2(@both, (a natp), (b natp))";
    let primitive_source = "a = assume((a natp))\nb = assume((b natp))\np = ax_natp_plus(a, b)\none = mp(@a, @p)\nboth = mp(@b, @one)\nr1 = deduct(@both, (a natp))\nr = deduct(@r1, (b natp))";
    let (mk, me) = run(macro_source);
    let (pk, pe) = run(primitive_source);
    assert_eq!(trace(&mk, &me), trace(&pk, &pe));
    assert!(me.conclusion.is_closed());
}

#[test]
fn checks_imported_successor_cancellation() {
    let (kernel, execution) = run(SUCC_CANCEL_IMPORTED);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "(((0 succ) ((0 succ) succ) =) (0 (0 succ) =) →)"
    );
    assert!(execution.steps.iter().any(|s| s.name == "inj::inj"));
    assert!(execution
        .steps
        .iter()
        .any(|s| s.rule == "import/ax_succ_injective"));
    assert!(execution.steps.iter().any(|s| s.rule == "deduct"));
}

#[test]
fn checks_universal_plus_associativity() {
    let (kernel, execution) = run(PLUS_ASSOC_UNIVERSAL);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        zeta_syntax::pretty(&kernel, execution.conclusion.prop()),
        "∀n. (natp(n) → ∀m. (natp(m) → ∀k. (natp(k) → (((n + m) + k) = (n + (m + k))))))"
    );
    assert!(execution
        .steps
        .iter()
        .any(|s| s.rule == "import/ax_nat_ind"));
    assert_eq!(execution.steps.last().unwrap().rule, "forall_intro");
}

#[test]
fn instantiates_imported_associativity_at_a_compound_term() {
    let (kernel, execution) = run(PLUS_ASSOC_INSTANTIATED);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "((((0 0 +) 0 +) 0 +) ((0 0 +) (0 0 +) +) =)"
    );
    assert!(execution.steps.iter().any(|s| s.name == "assoc::result"));
    assert_eq!(
        execution
            .steps
            .iter()
            .filter(|s| s.rule == "ax_forall_inst")
            .count(),
        3
    );
}

#[test]
fn checks_plus_assoc_induct_c() {
    let (kernel, execution) = run(PLUS_ASSOC_INDUCT_C);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "((a natp) ((b natp) ((→ natp (= ((a b +) +) ((a +) (b +) B) Φ) Φ) ∀) →) →)"
    );
    assert!(execution.steps.iter().any(|s| s.rule == "ax_nat_ind"));
    assert!(execution.steps.iter().any(|s| s.rule == "deduct"));
}

#[test]
fn checks_unified_plus_assoc_components_entrypoint() {
    let (kernel, execution) = run(PLUS_ASSOC_COMPONENTS);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "((((a b +) c +) (a (b c +) +) =) ((a natp) ((b natp) ((c natp) (((a b +) (c succ) +) (a (b (c succ) +) +) =) →) →) →) →)"
    );
    assert!(execution.steps.iter().any(|s| s.name == "base::closed"));
    assert!(execution.steps.iter().any(|s| s.name == "succ::closed"));
}

#[test]
fn checks_imported_plus_assoc_zero_composition() {
    let (kernel, execution) = run(IMPORTED_PLUS_ASSOC_ZERO);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "((a natp) ((b natp) (((a b +) 0 +) (a (b 0 +) +) =) →) →)"
    );
    assert!(execution.steps.iter().any(|s| s.rule == "import/mp"));
    assert!(execution.steps.iter().any(|s| s.name == "assoc0::closed"));
}

#[test]
fn checks_imported_plus_assoc_succ_composition() {
    let (kernel, execution) = run(IMPORTED_PLUS_ASSOC_SUCC);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "((((a b +) c +) (a (b c +) +) =) ((a natp) ((b natp) ((c natp) (((a b +) (c succ) +) (a (b (c succ) +) +) =) →) →) →) →)"
    );
    assert!(execution
        .steps
        .iter()
        .any(|s| s.rule == "import/ax_plus_succ"));
    assert!(execution.steps.iter().any(|s| s.name == "assocs::closed"));
}

#[test]
fn checks_plus_assoc_succ_component() {
    let (kernel, execution) = run(PLUS_ASSOC_SUCC);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "((((a b +) c +) (a (b c +) +) =) ((a natp) ((b natp) ((c natp) (((a b +) (c succ) +) (a (b (c succ) +) +) =) →) →) →) →)"
    );
    assert!(execution.steps.iter().any(|s| s.rule == "ax_plus_succ"));
    assert!(execution.steps.iter().any(|s| s.rule == "ax_eq_trans"));
}

#[test]
fn checks_plus_assoc_zero_component() {
    let (kernel, execution) = run(PLUS_ASSOC_ZERO);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "((a natp) ((b natp) (((a b +) 0 +) (a (b 0 +) +) =) →) →)"
    );
    assert!(execution.steps.iter().any(|s| s.rule == "ax_eq_trans"));
    assert!(execution.steps.iter().any(|s| s.rule == "rewrite"));
}

#[test]
fn checks_compound_left_zero_rewrite_lemma() {
    let (kernel, execution) = run(COMPOUND_LEFT_ZERO);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "((a natp) ((a b +) ((a 0 +) b +) =) →)"
    );
    assert!(execution.steps.iter().any(|s| s.rule == "rewrite"));
}

#[test]
fn checks_compound_plus_zero_lemma() {
    let (kernel, execution) = run(COMPOUND_PLUS_ZERO);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "((a natp) ((b natp) (((a b +) 0 +) (a b +) =) →) →)"
    );
    assert!(execution.steps.iter().any(|s| s.rule == "ax_natp_plus"));
    assert!(execution.steps.iter().any(|s| s.rule == "deduct"));
}

#[test]
fn checks_parameterized_successor_injective_lemma() {
    let (kernel, execution) = run(LIBRARY_PARAM);
    assert!(execution.conclusion.is_closed());
    // The lemma is a schema: `x` and `y` stay free, so no file-level
    // specialization is needed.
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "(((x succ) (y succ) =) (x y =) →)"
    );

    let (kernel, execution) = run(LIBRARY_PARAM_USE);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "(((a succ) (b succ) =) (a b =) →)"
    );
    // Both substitutions were checked independently in the same kernel.
    assert!(execution.steps.iter().any(|s| s.name == "inst0::inj"));
    assert!(execution.steps.iter().any(|s| s.name == "inst1::inj"));
}

#[test]
fn checks_successor_separation_example() {
    let (kernel, execution) = run(SUCC_SEPARATION);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "(((0 succ) 0 =) False →)"
    );
    assert!(execution.steps.iter().any(|s| s.rule == "ax_succ_ne_zero"));
    assert!(execution
        .steps
        .iter()
        .any(|s| s.rule == "ax_succ_injective"));
}

#[test]
fn imports_replay_a_closed_script_in_the_same_kernel() {
    let (kernel, execution) = run(IMPORTED_ZERO);
    assert!(execution.conclusion.is_closed());
    assert_eq!(kernel.rpn(execution.conclusion.prop()), "(0 (0 0 +) =)");
    assert!(execution.steps.iter().any(|s| s.name == "zero::goal"));
    assert!(execution.steps.iter().any(|s| s.rule == "import/mp"));
    assert_eq!(execution.steps.len(), 15);
}

#[test]
fn imports_reject_open_and_missing_proofs() {
    let open = "import bad = \"../../examples/open_import.zp\"\nresult = ax_eq_refl(0)";
    std::fs::write("../../examples/open_import.zp", "h = assume((0 natp))\n")
        .expect("write fixture");
    let result = execute(&parse_script(open).unwrap(), &mut Kernel::new());
    std::fs::remove_file("../../examples/open_import.zp").expect("remove fixture");
    assert!(result.unwrap_err().message.contains("not closed"));

    let missing = parse_script("import missing = \"examples/no_such_file.zp\"").unwrap();
    let result = execute(&missing, &mut Kernel::new());
    assert!(result
        .unwrap_err()
        .message
        .contains("cannot read imported proof"));
}

#[test]
fn import_depth_is_bounded() {
    let fixture = (0..34)
        .map(|i| format!("import p{i} = \"import_depth_{}.zp\"\n", i + 1))
        .collect::<String>();
    for i in 0..34 {
        let source = if i == 33 {
            "p = ax_eq_refl(0)\n".to_owned()
        } else {
            fixture.lines().nth(i).unwrap().to_owned()
        };
        std::fs::write(format!("../../examples/import_depth_{i}.zp"), source).unwrap();
    }
    let result = execute(
        &parse_script("import p = \"../../examples/import_depth_0.zp\"").unwrap(),
        &mut Kernel::new(),
    );
    for i in 0..34 {
        std::fs::remove_file(format!("../../examples/import_depth_{i}.zp")).unwrap();
    }
    assert!(result.unwrap_err().message.contains("nesting exceeds"));
}

#[test]
fn point_free_helpers_reconstruct_the_plus_zero_axiom() {
    let (kernel, execution) = run(POINT_FREE_HELPERS);
    assert!(execution.conclusion.is_closed());
    // `generalize` infers the predicate by bracket abstraction, so the result
    // is literally the `∀` statement of `ax_plus_0`.
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "((→ natp (= (+ 0 C) I Φ) Φ) ∀)"
    );
}

#[test]
fn inst_trace_matches_the_manual_expansion() {
    let via_macro = "plus0 = ax_plus_0()\nat = inst(@plus0, x)\ncheck ((x natp) ((x 0 +) x =) →)";
    let manual = "term P = λn. ((n natp) ((n 0 +) n =) →)\nplus0 = ax_plus_0()\nraw = instantiate_mp(@plus0, $P, x)\nat = unfold_pred(@raw, $P, x)\ncheck ((x natp) ((x 0 +) x =) →)";
    let (macro_kernel, macro_execution) = run(via_macro);
    let (manual_kernel, manual_execution) = run(manual);
    assert_eq!(
        trace(&macro_kernel, &macro_execution),
        trace(&manual_kernel, &manual_execution)
    );
}

#[test]
fn readable_check_target_rejects_a_different_predicate() {
    let source = "plus0 = ax_plus_0()\nat = inst(@plus0, x)\nh = assume((x natp))\neq = mp(@h, @at)\nimp = deduct(@eq, (x natp))\nall = generalize(x, @imp)\ncheck (λa. ((a natp) ((a 0 +) (a succ) =) →) ∀)";
    let script = parse_script(source).expect("script parses");
    let result = execute(&script, &mut Kernel::new());
    assert!(result.is_err());
    assert!(
        result.unwrap_err().message.contains("check failed"),
        "wrong predicate must be rejected"
    );
}

#[test]
fn normalize_then_inst_reaches_the_same_instance() {
    let source = "plus0 = ax_plus_0()\nat = inst(@plus0, 0)\nh = ax_natp_0()\neq = mp(@h, @at)\ncheck ((0 0 +) 0 =)";
    run(source);
}

// ---------------------------------------------------------------------------
// import system: multi-lemma exports, parameter scoping, substitution, cache
// ---------------------------------------------------------------------------

/// A `.zp` fixture written next to the bundled examples and removed on drop.
struct Fixture {
    path: std::path::PathBuf,
}

impl Fixture {
    fn new(name: &str, source: &str) -> Self {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../examples")
            .join(name);
        std::fs::write(&path, source).expect("write fixture");
        Self { path }
    }

    fn name(&self) -> &str {
        self.path
            .file_name()
            .and_then(|name| name.to_str())
            .expect("fixture file name")
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

fn run_with_base(source: &str, base: &Path) -> (Kernel, Execution) {
    let script = parse_script(source).expect("script parses");
    let mut kernel = Kernel::new();
    let execution = execute_with_base(&script, &mut kernel, base).expect("script checks");
    (kernel, execution)
}

fn examples_dir() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples")
}

#[test]
fn imports_execute_before_the_steps_of_their_file() {
    // The import line is written *after* the step that uses it: declarations
    // are hoisted, so `@lib` and `@lib::w` are already available.
    let (kernel, execution) =
        run("use = mp(@lib::w, @lib)\nimport lib = \"library_multi.zp\"\ncheck (0 natp)");
    assert!(execution.conclusion.is_closed());
    assert_eq!(kernel.rpn(execution.conclusion.prop()), "(0 natp)");
}

#[test]
fn a_library_file_checks_on_its_own() {
    let (kernel, execution) = run(LIBRARY_MULTI);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "((0 natp) (0 natp) →)"
    );
    // The file keeps an open derivation (`h`) that importers can discharge.
    assert!(execution.steps.iter().any(|step| step.name == "h"));
}

#[test]
fn a_library_file_exports_every_named_step() {
    let (kernel, execution) = run(LIBRARY_USE);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "((0 natp) (0 natp) →)"
    );

    // `@multi::w`, `@multi` (the file conclusion), `@multi::discharged` and
    // `@multi::h` (an open derivation) all resolved, as did `$multi::zero_natp`.
    for expected in ["multi::h", "multi::w", "multi::discharged", "step", "again"] {
        assert!(
            execution.steps.iter().any(|step| step.name == expected),
            "missing step {expected}: {:#?}",
            execution
                .steps
                .iter()
                .map(|step| step.name.as_str())
                .collect::<Vec<_>>()
        );
    }
    let open = execution
        .steps
        .iter()
        .find(|step| step.name == "multi::h")
        .expect("open imported step");
    assert_eq!(open.hypotheses.len(), 1, "open step keeps its hypothesis");
}

#[test]
fn imported_parameters_get_a_private_atom_namespace() {
    let nat_lib = Fixture::new(
        "fixture_nat_param_lib.zp",
        "s = assume(((a succ) 0 =))\nr = deduct(@s, ((a succ) 0 =))\ncheck (((a succ) 0 =) ((a succ) 0 =) →)\n",
    );

    // The importing file uses `a` as a Proposition after importing a lemma that
    // uses its own `a` at Nat.  Before parameter scoping this pinned the
    // caller's `a` and the file was rejected at the check.
    let source = format!(
        "import lib = \"{}\"\nh = assume(a)\nd = deduct(@h, a)\ncheck (a a →)\n",
        nat_lib.name()
    );
    let (kernel, execution) = run_with_base(&source, &examples_dir());
    assert_eq!(kernel.rpn(execution.conclusion.prop()), "(a a →)");
    let imported = execution
        .steps
        .iter()
        .find(|step| step.name == "lib::r")
        .expect("imported step");
    let rpn = kernel.rpn(imported.prop);
    assert!(rpn.contains("a@lib"), "private atom expected in {rpn}");

    // Two sibling libraries may use the same spelling `a` at different sorts:
    // each import gets its own scope, so neither pins the other or the caller.
    let prop_lib = Fixture::new(
        "fixture_prop_param_lib.zp",
        "s = assume(a)\nr = deduct(@s, a)\ncheck (a a →)\n",
    );
    let source = format!(
        "import N = \"{}\"\nimport P = \"{}\"\nh = assume(a)\nd = deduct(@h, a)\ncheck (a a →)\n",
        nat_lib.name(),
        prop_lib.name()
    );
    let (kernel, execution) = run_with_base(&source, &examples_dir());
    assert_eq!(kernel.rpn(execution.conclusion.prop()), "(a a →)");
    let nat_step = execution
        .steps
        .iter()
        .find(|step| step.name == "N::r")
        .expect("nat library step");
    let prop_step = execution
        .steps
        .iter()
        .find(|step| step.name == "P::r")
        .expect("prop library step");
    assert!(kernel.rpn(nat_step.prop).contains("a@N"));
    assert!(kernel.rpn(prop_step.prop).contains("a@P"));

    // The parameter is addressable from the importer as `$lib::a`.
    let source = format!(
        "import lib = \"{}\"\nh = assume(((($lib::a succ) 0 =)))\nd = deduct(@h, (($lib::a succ) 0 =))\ncheck (((($lib::a succ) 0 =) (($lib::a succ) 0 =) →))\n",
        nat_lib.name()
    );
    let (kernel, execution) = run_with_base(&source, &examples_dir());
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "(((a@lib succ) 0 =) ((a@lib succ) 0 =) →)"
    );
}

#[test]
fn import_substitutions_instantiate_free_parameters() {
    let (kernel, execution) = run(LIBRARY_PARAM_USE);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "(((a succ) (b succ) =) (a b =) →)"
    );
    let instances: Vec<String> = execution
        .steps
        .iter()
        .filter(|step| step.rule == "import/ax_succ_injective")
        .map(|step| kernel.rpn(step.prop))
        .collect();
    assert_eq!(
        instances,
        vec![
            "(((0 succ) ((0 succ) succ) =) (0 (0 succ) =) →)".to_owned(),
            "(((a succ) (b succ) =) (a b =) →)".to_owned(),
        ]
    );
}

#[test]
fn import_bindings_must_match_a_free_parameter() {
    let nat_lib = Fixture::new(
        "fixture_binding_lib.zp",
        "s = assume(((a succ) 0 =))\nr = deduct(@s, ((a succ) 0 =))\ncheck (((a succ) 0 =) ((a succ) 0 =) →)\n",
    );
    let base = examples_dir();

    let unused = format!("import lib = \"{}\" (zzz := 0)\n", nat_lib.name());
    let error =
        execute_with_base(&parse_script(&unused).unwrap(), &mut Kernel::new(), &base).unwrap_err();
    assert!(
        error.message.contains("not a free parameter"),
        "{}",
        error.message
    );

    let reserved = format!("import lib = \"{}\" (natp := 0)\n", nat_lib.name());
    let error = execute_with_base(&parse_script(&reserved).unwrap(), &mut Kernel::new(), &base)
        .unwrap_err();
    assert!(
        error.message.contains("reserved constant `natp`"),
        "{}",
        error.message
    );
}

#[test]
fn import_binding_syntax_errors_are_reported_at_parse_time() {
    for (source, expected) in [
        (
            "import x = \"a.zp\" (a := 0, a := 1)",
            "duplicate import parameter",
        ),
        ("import x = \"a.zp\" (a 0)", "expected `param := term`"),
        ("import x = \"a.zp\" junk", "after the import path"),
        ("import x = \"a.zp\" (a := )", "missing term"),
        ("import x = \"a.zp\" ()", "empty import parameter list"),
    ] {
        let error = parse_script(source).expect_err(source);
        assert!(
            error.message.contains(expected),
            "{source}: {}",
            error.message
        );
    }
}

#[test]
fn a_diamond_import_reuses_the_checked_result() {
    let _base = Fixture::new(
        "fixture_diamond_base.zp",
        "z = ax_natp_0()\ncheck (0 natp)\n",
    );
    let left = Fixture::new(
        "fixture_diamond_left.zp",
        "import b = \"fixture_diamond_base.zp\"\nk = ax_eq_refl(0)\ncheck (0 0 =)\n",
    );
    let right = Fixture::new(
        "fixture_diamond_right.zp",
        "import b = \"fixture_diamond_base.zp\"\nk = ax_eq_refl(0)\ncheck (0 0 =)\n",
    );
    let source = format!(
        "import A = \"{}\"\nimport B = \"{}\"\ncheck (0 0 =)\n",
        left.name(),
        right.name()
    );
    let (kernel, execution) = run_with_base(&source, &examples_dir());

    let replayed: Vec<&str> = execution
        .steps
        .iter()
        .filter(|step| step.rule == "import/import/ax_natp_0")
        .map(|step| step.name.as_str())
        .collect();
    let cached: Vec<&str> = execution
        .steps
        .iter()
        .filter(|step| step.rule == "import/import/cached/ax_natp_0")
        .map(|step| step.name.as_str())
        .collect();
    assert_eq!(replayed, vec!["A::b::z"], "the shared base is checked once");
    assert_eq!(
        cached,
        vec!["B::b::z"],
        "the second import reuses the checked theorem"
    );

    // Both spellings still reach the same closed theorem.
    assert_eq!(
        kernel.rpn(
            execution
                .steps
                .iter()
                .find(|step| step.name == "A::b::z")
                .unwrap()
                .prop
        ),
        kernel.rpn(
            execution
                .steps
                .iter()
                .find(|step| step.name == "B::b::z")
                .unwrap()
                .prop
        )
    );
}

#[test]
fn checks_multiplication_by_one() {
    let (kernel, execution) = run(MUL_ONE);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "((→ natp (= (* (0 succ) C) I Φ) Φ) ∀)"
    );
    assert!(execution.steps.iter().any(|step| step.rule == "ax_mul_0"));
    assert!(execution
        .steps
        .iter()
        .any(|step| step.rule == "ax_mul_succ"));
}

#[test]
fn checks_doubling_through_the_library_lemma() {
    let (kernel, execution) = run(MUL_TWO);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "((→ natp (= (* ((0 succ) succ) C) (+ I S) Φ) Φ) ∀)"
    );
    // The `a * 1 = a` lemma is replayed from `mul_one.zp` at the caller's `a`.
    assert!(execution
        .steps
        .iter()
        .any(|step| step.name == "one::all#13"));
    assert!(execution
        .steps
        .iter()
        .any(|step| step.rule == "import/ax_mul_0"));
}

#[test]
fn checks_zero_times_universal() {
    let (kernel, execution) = run(ZERO_MUL);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "((→ natp ((= (0 *) B) 0 C) Φ) ∀)"
    );
    assert!(execution.steps.iter().any(|step| step.rule == "ax_nat_ind"));
}

// ---------------------------------------------------------------------------
// classical opt-in
// ---------------------------------------------------------------------------

fn run_err(source: &str) -> zeta_syntax::ExecError {
    let script = parse_script(source).expect("script parses");
    execute_with_base(&script, &mut Kernel::new(), &examples_dir()).expect_err("must be rejected")
}

#[test]
fn ax_lem_requires_a_classical_declaration() {
    let error = run_err("lem = ax_lem((0 natp))\n");
    assert!(
        error.message.contains("requires `classical`"),
        "{}",
        error.message
    );

    // The same step is accepted after the declaration, and the spelling is
    // case-insensitive.
    for declaration in ["classical", "Classical"] {
        let source = format!("{declaration}\nlem = ax_lem(p)\ncheck (p (p False →) ∨)\n");
        let (kernel, execution) = run(&source);
        assert_eq!(kernel.rpn(execution.conclusion.prop()), "(p (p False →) ∨)");
    }
}

#[test]
fn importing_a_classical_proof_requires_the_same_declaration() {
    let error = run_err("import dne = \"classical_dne.zp\" (p := (0 0 =))\n");
    assert!(
        error.message.contains("depends on classical axioms"),
        "{}",
        error.message
    );

    let source = "classical\nimport dne = \"classical_dne.zp\" (p := (0 0 =))\n";
    let (kernel, execution) = run_with_base(source, &examples_dir());
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "((((0 0 =) False →) False →) (0 0 =) →)"
    );
}

#[test]
fn a_classical_declaration_that_uses_no_axiom_stays_importable() {
    // The gate is on *use*, not on the declaration: a file that declares
    // `classical` but proves its theorem constructively does not infect its
    // importers.
    let library = Fixture::new(
        "fixture_classical_unused.zp",
        "classical\nz = ax_natp_0()\ncheck (0 natp)\n",
    );
    let source = format!("import c = \"{}\"\ncheck (0 natp)\n", library.name());
    let (kernel, execution) = run_with_base(&source, &examples_dir());
    assert!(execution.conclusion.is_closed());
    assert_eq!(kernel.rpn(execution.conclusion.prop()), "(0 natp)");
}

#[test]
fn classical_directive_placement_and_syntax() {
    for (source, expected) in [
        (
            "z = ax_natp_0()\nclassical\ncheck (0 natp)",
            "first statement",
        ),
        ("classical\nclassical\ncheck (0 natp)", "duplicate"),
        ("classical now\ncheck (0 natp)", "takes no arguments"),
    ] {
        let error = parse_script(source).expect_err(source);
        assert!(
            error.message.contains(expected),
            "{source}: {}",
            error.message
        );
    }
}

#[test]
fn checks_the_classical_examples() {
    let (kernel, execution) = run(CLASSICAL_DNE);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        kernel.rpn(execution.conclusion.prop()),
        "(((p False →) False →) p →)"
    );
    assert!(execution.steps.iter().any(|step| step.rule == "ax_lem"));

    let (kernel, execution) = run(CLASSICAL_USE);
    assert!(execution.conclusion.is_closed());
    assert_eq!(kernel.rpn(execution.conclusion.prop()), "(0 0 =)");
}
