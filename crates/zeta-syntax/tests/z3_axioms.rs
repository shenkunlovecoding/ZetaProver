//! Z3 syntax/executor contract tests for the remaining ZF axioms.
//!
//! The trusted kernel builds the fixed templates for union, power set,
//! infinity and foundation.  These untrusted front-end tests verify the rule
//! table, parser arities, theory diagnostics, executor dispatch, exact
//! template matching, trace reporting and sort rollback.

use std::collections::HashMap;

use zeta_core::{Kernel, TermId, Theory};
use zeta_syntax::rules::{
    rule_allowed_in, rule_arity, rule_kind, rule_required_theory, RuleKind, AXIOMS,
};
use zeta_syntax::{execute, intern, parse_script, parse_term, Execution};

const UNION_SRC: &str = "λa. λu. ((λx. ((x u ∈) ((λy. ((y a ∈) (x y ∈) ∧)) ∃) =)) ∀)";
const POWER_SRC: &str = "λa. λp. ((λx. ((x p ∈) ((λt. ((t x ∈) (t a ∈) →)) ∀) =)) ∀)";
const EMPTY_SRC: &str = "λe. ((λz. ((z e ∈) False →)) ∀)";
const SUCC_SRC: &str = "λx. λs. ((λt. ((t s ∈) ((t x ∈) (t x =) ∨) =)) ∀)";
const IND_SRC: &str = "λi. (((λe. ((e $Empty) (e i ∈) ∧)) ∃) ((λx. ((x i ∈) ((λs. ((s i ∈) (x s $Succ) ∧)) ∃) →)) ∀) ∧)";
const NONEMPTY_SRC: &str = "λa. ((λx. (x a ∈)) ∃)";
const REGULAR_SRC: &str = "λa. ((λx. ((x a ∈) (((λy. ((y x ∈) (y a ∈) ∧)) ∃) False →) ∧)) ∃)";

fn theory_decl(theory: Theory) -> &'static str {
    match theory {
        Theory::Pa => "pa",
        Theory::Zf => "zf",
        Theory::Zfc => "zfc",
    }
}

fn run(source: &str, theory: Theory) -> (Kernel, Execution) {
    let script = parse_script(source).expect("script parses");
    let mut kernel = Kernel::with_theory(theory);
    let execution = execute(&script, &mut kernel).expect("script checks");
    (kernel, execution)
}

fn intern_text(kernel: &mut Kernel, env: &HashMap<String, TermId>, source: &str) -> TermId {
    let expr = parse_term(source).unwrap_or_else(|err| panic!("{source}: {err}"));
    intern(kernel, env, &expr).unwrap_or_else(|err| panic!("{source}: {err}"))
}

fn step_prop(execution: &Execution, name: &str) -> TermId {
    execution
        .steps
        .iter()
        .find(|step| step.name == name)
        .unwrap_or_else(|| panic!("missing step `{name}`"))
        .prop
}

fn is_sort_error(err: &zeta_syntax::ExecError) -> bool {
    err.message.contains("wrong sort") || err.message.contains("sort mismatch")
}

#[test]
fn z3_rules_are_advertised_and_restricted_to_set_theories() {
    let expected = [
        (
            "ax_union",
            1,
            "ax_union(a)",
            "∃u ∀x (x∈u ↔ ∃y∈a (x∈y)) (union)",
        ),
        (
            "ax_power",
            1,
            "ax_power(a)",
            "∃p ∀x (x∈p ↔ x⊆a) (power set)",
        ),
        (
            "ax_infinity",
            0,
            "ax_infinity()",
            "∃i Ind(i) (infinity: inductive set exists)",
        ),
        (
            "ax_foundation",
            1,
            "ax_foundation(a)",
            "(∃x (x∈a)) → ∃x∈a ¬∃y (y∈x ∧ y∈a) (foundation/regularity)",
        ),
    ];
    for (name, arity, signature, summary) in expected {
        let info = AXIOMS
            .iter()
            .find(|info| info.name == name)
            .unwrap_or_else(|| panic!("missing {name}"));
        assert_eq!(info.arity, arity, "{name}");
        assert_eq!(info.signature, signature, "{name}");
        assert_eq!(info.summary, summary, "{name}");
        assert_eq!(rule_arity(name), Some(arity), "{name}");
        assert_eq!(rule_kind(name), Some(RuleKind::Axiom), "{name}");
        assert_eq!(rule_required_theory(name), Some("ZF or ZFC"), "{name}");
        assert!(!rule_allowed_in(name, Theory::Pa), "{name}");
        assert!(rule_allowed_in(name, Theory::Zf), "{name}");
        assert!(rule_allowed_in(name, Theory::Zfc), "{name}");
    }
}

#[test]
fn z3_axiom_arities_parse_and_reject_wrong_argument_counts() {
    for source in [
        "theory zf\np = ax_union(a)\n",
        "theory zf\np = ax_power(a)\n",
        "theory zfc\np = ax_infinity()\n",
        "theory zfc\np = ax_foundation(a)\n",
    ] {
        parse_script(source).unwrap_or_else(|err| panic!("{source}: {err}"));
    }

    let bad_calls = [
        ("ax_union", 1, "theory zf\np = ax_union()\n"),
        ("ax_union", 1, "theory zf\np = ax_union(a, b)\n"),
        ("ax_power", 1, "theory zf\np = ax_power()\n"),
        ("ax_power", 1, "theory zf\np = ax_power(a, b)\n"),
        ("ax_infinity", 0, "theory zf\np = ax_infinity(a)\n"),
        ("ax_infinity", 0, "theory zf\np = ax_infinity(a, b)\n"),
        ("ax_foundation", 1, "theory zf\np = ax_foundation()\n"),
        ("ax_foundation", 1, "theory zf\np = ax_foundation(a, b)\n"),
    ];
    for (name, arity, source) in bad_calls {
        let err = parse_script(source).expect_err(source);
        assert_eq!(err.line, 2, "{name}: {err}");
        assert!(
            err.message.contains(&format!("expects {arity} argument")),
            "{name}: {err}"
        );
    }
}

#[test]
fn pa_rejects_z3_axiom_calls_with_theory_diagnostics() {
    let cases = [
        ("theory pa\nbad = ax_union(a)\n", "ax_union"),
        ("theory pa\nbad = ax_power(a)\n", "ax_power"),
        ("theory pa\nbad = ax_infinity()\n", "ax_infinity"),
        ("theory pa\nbad = ax_foundation(a)\n", "ax_foundation"),
    ];
    for (source, rule) in cases {
        let script = parse_script(source).unwrap();
        let mut kernel = Kernel::new();
        let err = execute(&script, &mut kernel).unwrap_err();
        assert_eq!(err.line, 2, "{rule}: {err}");
        assert_eq!(err.step.as_deref(), Some("bad"), "{rule}: {err}");
        assert_eq!(err.completed, 0, "{rule}: {err}");
        assert!(
            err.message.contains(&format!("rule `{rule}`")),
            "{rule}: {err}"
        );
        assert!(
            err.message.contains("required theory ZF or ZFC"),
            "{rule}: {err}"
        );
        assert!(err.message.contains("actual theory PA"), "{rule}: {err}");

        // A rejected PA call leaves the kernel usable for later valid steps.
        let good = parse_script("theory pa\np = ax_eq_refl(0)\n").unwrap();
        let execution = execute(&good, &mut kernel)
            .unwrap_or_else(|err| panic!("{rule}: PA kernel poisoned: {err}"));
        assert!(execution.conclusion.is_closed(), "{rule}");
        assert_eq!(execution.used_axioms, vec!["ax_eq_refl".to_owned()]);
    }
}

#[test]
fn pa_kernel_direct_calls_reject_z3_axioms_without_pinning_parameters() {
    let mut kernel = Kernel::new();
    let a = kernel.atom("a");
    let err = kernel.ax_union(a).unwrap_err();
    assert!(err.to_string().contains("ax_union"), "{err}");
    let err = kernel.ax_power(a).unwrap_err();
    assert!(err.to_string().contains("ax_power"), "{err}");
    let err = kernel.ax_infinity().unwrap_err();
    assert!(err.to_string().contains("ax_infinity"), "{err}");
    let err = kernel.ax_foundation(a).unwrap_err();
    assert!(err.to_string().contains("ax_foundation"), "{err}");
    // The rejected set-theory calls did not poison the PA kernel.
    let refl = kernel.ax_eq_refl(a).expect("PA kernel remains usable");
    assert!(refl.is_closed());
}

#[test]
fn natural_script_terms_match_z3_kernel_templates_exactly() {
    for theory in [Theory::Zf, Theory::Zfc] {
        let source = format!(
            "theory {}\nterm UnionPred = {}\nterm PowerPred = {}\nterm Empty = {}\nterm Succ = {}\nterm Ind = {}\nterm NonEmpty = {}\nterm Regular = {}\nun = ax_union(a)\npow = ax_power(a)\ninf = ax_infinity()\nfound = ax_foundation(a)\n",
            theory_decl(theory),
            UNION_SRC,
            POWER_SRC,
            EMPTY_SRC,
            SUCC_SRC,
            IND_SRC,
            NONEMPTY_SRC,
            REGULAR_SRC
        );
        let (mut kernel, execution) = run(&source, theory);

        let union_pred_t = intern_text(&mut kernel, &HashMap::new(), UNION_SRC);
        let power_pred_t = intern_text(&mut kernel, &HashMap::new(), POWER_SRC);
        let empty_t = intern_text(&mut kernel, &HashMap::new(), EMPTY_SRC);
        let succ_t = intern_text(&mut kernel, &HashMap::new(), SUCC_SRC);
        let mut ind_env = HashMap::new();
        ind_env.insert("Empty".to_owned(), empty_t);
        ind_env.insert("Succ".to_owned(), succ_t);
        let ind_t = intern_text(&mut kernel, &ind_env, IND_SRC);
        let nonempty_t = intern_text(&mut kernel, &HashMap::new(), NONEMPTY_SRC);
        let regular_t = intern_text(&mut kernel, &HashMap::new(), REGULAR_SRC);
        let a_t = intern_text(&mut kernel, &HashMap::new(), "a");

        let mut env = HashMap::new();
        env.insert("UnionPred".to_owned(), union_pred_t);
        env.insert("PowerPred".to_owned(), power_pred_t);
        env.insert("Empty".to_owned(), empty_t);
        env.insert("Succ".to_owned(), succ_t);
        env.insert("Ind".to_owned(), ind_t);
        env.insert("NonEmpty".to_owned(), nonempty_t);
        env.insert("Regular".to_owned(), regular_t);

        // ax_union(a) must be exactly ∃ (UnionPred a).
        let union_prop = step_prop(&execution, "un");
        let union_arg_expected = kernel.app(union_pred_t, &[a_t]);
        assert_eq!(
            union_prop,
            intern_text(&mut kernel, &env, "((a $UnionPred) ∃)"),
            "{theory:?}"
        );
        let (head, args) = kernel
            .as_app(union_prop)
            .expect("ax_union conclusion is an application");
        assert_eq!(kernel.atom_name(head), "∃", "{theory:?}");
        assert_eq!(args.len(), 1, "{theory:?}");
        assert_eq!(args[0], union_arg_expected, "{theory:?}");

        // ax_power(a) must be exactly ∃ (PowerPred a).
        let power_prop = step_prop(&execution, "pow");
        let power_arg_expected = kernel.app(power_pred_t, &[a_t]);
        assert_eq!(
            power_prop,
            intern_text(&mut kernel, &env, "((a $PowerPred) ∃)"),
            "{theory:?}"
        );
        let (head, args) = kernel
            .as_app(power_prop)
            .expect("ax_power conclusion is an application");
        assert_eq!(kernel.atom_name(head), "∃", "{theory:?}");
        assert_eq!(args.len(), 1, "{theory:?}");
        assert_eq!(args[0], power_arg_expected, "{theory:?}");

        // ax_infinity() must be exactly ∃ Ind.
        let inf_prop = step_prop(&execution, "inf");
        assert_eq!(
            inf_prop,
            intern_text(&mut kernel, &env, "($Ind ∃)"),
            "{theory:?}"
        );
        let (head, args) = kernel
            .as_app(inf_prop)
            .expect("ax_infinity conclusion is an application");
        assert_eq!(kernel.atom_name(head), "∃", "{theory:?}");
        assert_eq!(args.len(), 1, "{theory:?}");
        assert_eq!(args[0], ind_t, "{theory:?}");

        // ax_foundation(a) must be exactly NonEmpty(a) → Regular(a).
        let found_prop = step_prop(&execution, "found");
        let nonempty_expected = kernel.app(nonempty_t, &[a_t]);
        let regular_expected = kernel.app(regular_t, &[a_t]);
        assert_eq!(
            found_prop,
            intern_text(&mut kernel, &env, "((a $NonEmpty) (a $Regular) →)"),
            "{theory:?}"
        );
        let (head, args) = kernel
            .as_app(found_prop)
            .expect("ax_foundation conclusion is an implication");
        assert_eq!(kernel.atom_name(head), "→", "{theory:?}");
        assert_eq!(args.len(), 2, "{theory:?}");
        assert_eq!(args[0], nonempty_expected, "{theory:?}");
        assert_eq!(args[1], regular_expected, "{theory:?}");
    }
}

#[test]
fn zf_and_zfc_execute_z3_axioms_with_sorted_trace() {
    for theory in [Theory::Zf, Theory::Zfc] {
        let source = format!(
            "theory {}\nunion = ax_union(a)\npower = ax_power(b)\ninfinity = ax_infinity()\nfoundation = ax_foundation(c)\n",
            theory_decl(theory)
        );
        let (_, execution) = run(&source, theory);
        assert!(execution.conclusion.is_closed(), "{theory:?}");
        assert_eq!(
            execution.used_axioms,
            vec![
                "ax_foundation".to_owned(),
                "ax_infinity".to_owned(),
                "ax_power".to_owned(),
                "ax_union".to_owned(),
            ],
            "{theory:?}"
        );
        let expected_steps = [
            ("union", "ax_union", 2),
            ("power", "ax_power", 3),
            ("infinity", "ax_infinity", 4),
            ("foundation", "ax_foundation", 5),
        ];
        assert_eq!(execution.steps.len(), expected_steps.len(), "{theory:?}");
        for (step, (name, rule, line)) in execution.steps.iter().zip(expected_steps) {
            assert_eq!(step.name, name, "{theory:?}");
            assert_eq!(step.rule, rule, "{theory:?}");
            assert_eq!(step.line, line, "{theory:?}");
            assert!(step.hypotheses.is_empty(), "{theory:?}");
        }
        assert_eq!(
            execution.conclusion.prop(),
            execution.steps.last().unwrap().prop,
            "{theory:?}"
        );
        let dag = execution
            .proof_dag
            .as_ref()
            .expect("primitive-only script has a proof DAG");
        assert_eq!(dag.nodes.len(), expected_steps.len(), "{theory:?}");
        for (node, (name, rule, _)) in dag.nodes.iter().zip(expected_steps) {
            assert_eq!(node.name, name, "{theory:?}");
            assert_eq!(node.rule, rule, "{theory:?}");
            assert!(node.closed, "{theory:?}");
        }
    }
}

#[test]
fn non_set_and_invalid_sort_arguments_are_rejected_with_rule_prefix() {
    let cases = [
        ("ax_union", "theory zf\nbad = ax_union((a a ∈))\n"),
        ("ax_power", "theory zf\nbad = ax_power((λx. (x a ∈)))\n"),
        ("ax_foundation", "theory zf\nbad = ax_foundation((a a ∈))\n"),
    ];
    for (rule, source) in cases {
        let script = parse_script(source).unwrap();
        let mut kernel = Kernel::with_theory(Theory::Zf);
        let err = execute(&script, &mut kernel).unwrap_err();
        assert_eq!(err.line, 2, "{rule}: {err}");
        assert_eq!(err.step.as_deref(), Some("bad"), "{rule}: {err}");
        assert_eq!(err.completed, 0, "{rule}: {err}");
        assert!(
            err.message.contains(&format!("{rule}:")),
            "{rule}: missing rule prefix: {err}"
        );
        assert!(is_sort_error(&err), "{rule}: expected sort error: {err}");
    }
}

#[test]
fn rejected_z3_calls_roll_back_parameter_sorts_for_later_valid_steps() {
    let cases = [
        ("theory zf\nbad = ax_union((x a ∈))\n", "ax_union"),
        ("theory zf\nbad = ax_power((x a ∈))\n", "ax_power"),
        ("theory zf\nbad = ax_foundation((x a ∈))\n", "ax_foundation"),
    ];
    for (bad_source, rule) in cases {
        let mut kernel = Kernel::with_theory(Theory::Zf);
        let bad = parse_script(bad_source).unwrap();
        let err = execute(&bad, &mut kernel).expect_err("non-Set argument must be rejected");
        assert_eq!(err.step.as_deref(), Some("bad"), "{bad_source}: {err}");
        assert!(
            err.message.contains(&format!("{rule}:")),
            "{bad_source}: {err}"
        );

        // x was constrained to Set while checking the failed call; after
        // rollback it can be used as a proposition, and a remains usable as a
        // Set in later valid steps of a fresh script on the same kernel.
        let good = parse_script(
            "theory zf\nh = assume(x)\nid = deduct(@h, x)\ns = ax_union(a)\np = ax_power(a)\nf = ax_foundation(a)\n",
        )
        .unwrap();
        let execution = execute(&good, &mut kernel)
            .unwrap_or_else(|err| panic!("{bad_source}: rollback failed: {err}"));
        assert!(execution.conclusion.is_closed(), "{bad_source}");
        assert_eq!(
            execution.used_axioms,
            vec![
                "ax_foundation".to_owned(),
                "ax_power".to_owned(),
                "ax_union".to_owned(),
            ],
            "{bad_source}"
        );
    }
}

#[test]
fn failed_later_step_preserves_previous_valid_steps_for_continuation() {
    let script = parse_script("theory zf\nok = ax_union(a)\nbad = ax_power((a a ∈))\n").unwrap();
    let mut kernel = Kernel::with_theory(Theory::Zf);
    let err = execute(&script, &mut kernel).unwrap_err();
    assert_eq!(err.line, 3, "{err}");
    assert_eq!(err.step.as_deref(), Some("bad"), "{err}");
    assert_eq!(err.completed, 1, "{err}");
    assert!(err.message.contains("ax_power:"), "{err}");

    let continuation = parse_script("theory zf\nlater = ax_infinity()\n").unwrap();
    let execution = execute(&continuation, &mut kernel)
        .unwrap_or_else(|err| panic!("continuation after rejection failed: {err}"));
    assert!(execution.conclusion.is_closed());
    assert_eq!(execution.used_axioms, vec!["ax_infinity".to_owned()]);
}
