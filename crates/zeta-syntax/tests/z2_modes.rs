//! Z2 syntax/executor contract tests for separation and replacement.
//!
//! These tests are untrusted front-end integration tests.  The trusted kernel
//! owns the first-order pattern checker; here we verify that the rule table,
//! parser, executor dispatch, theory diagnostics, and trace reporting line up
//! with the fixed `ax_sep` / `ax_repl` templates.

use std::collections::HashMap;

use zeta_core::{Kernel, TermId, Theory};
use zeta_syntax::rules::{
    rule_allowed_in, rule_arity, rule_kind, rule_required_theory, RuleKind, AXIOMS,
};
use zeta_syntax::{execute, intern, parse_script, parse_term, Execution};

const SEP_SRC: &str = "λa. λP. λb. ((λx. ((x b ∈) ((x a ∈) (x P) ∧) =)) ∀)";
const REPL_PREM_SRC: &str =
    "λa. λR. ((λx. ((x a ∈) ((λy. ((x y R) ((λz. ((x z R) (z y =) →)) ∀) ∧)) ∃) →)) ∀)";
const REPL_IMG_SRC: &str = "λa. λR. ((λb. ((λy. ((y b ∈) ((λx. ((x a ∈) (x y R) ∧)) ∃) =)) ∀)) ∃)";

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

#[test]
fn z2_rules_are_advertised_and_restricted_to_set_theories() {
    let expected = [
        (
            "ax_sep",
            2,
            "ax_sep(a, P)",
            "∃b ∀x (x∈b ↔ (x∈a ∧ P(x))) (separation; P must be first-order definable)",
        ),
        (
            "ax_repl",
            2,
            "ax_repl(a, R)",
            "(∀x∈a ∃!y R(x,y)) → ∃b ∀y (y∈b ↔ ∃x∈a R(x,y)) (replacement; R must be first-order definable)",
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
fn z2_axiom_arities_parse_for_two_arguments_and_reject_one_or_three() {
    for source in [
        "theory zf\np = ax_sep(a, P)\n",
        "theory zfc\np = ax_repl(a, R)\n",
    ] {
        parse_script(source).unwrap_or_else(|err| panic!("{source}: {err}"));
    }

    let bad_calls = [
        ("ax_sep", 2, "theory zf\np = ax_sep(a)\n"),
        ("ax_sep", 2, "theory zf\np = ax_sep(a, P, q)\n"),
        ("ax_repl", 2, "theory zf\np = ax_repl(a)\n"),
        ("ax_repl", 2, "theory zf\np = ax_repl(a, R, b)\n"),
    ];
    for (_name, arity, source) in bad_calls {
        let err = parse_script(source).expect_err(source);
        assert_eq!(err.line, 2, "{source}: {err}");
        assert!(
            err.message.contains(&format!("expects {arity} argument")),
            "{source}: {err}"
        );
    }
}

#[test]
fn pa_rejects_z2_axiom_calls_with_theory_diagnostics() {
    let cases = [
        ("theory pa\nbad = ax_sep(a, P)\n", "ax_sep"),
        ("theory pa\nbad = ax_repl(a, R)\n", "ax_repl"),
    ];
    for (source, rule) in cases {
        let script = parse_script(source).unwrap();
        let err = execute(&script, &mut Kernel::new()).unwrap_err();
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
    }
}

#[test]
fn pa_kernel_direct_calls_reject_z2_axioms_without_pinning_parameters() {
    let mut kernel = Kernel::new();
    let a = kernel.atom("a");
    let p = kernel.atom("P");
    let err = kernel.ax_sep(a, p).unwrap_err();
    assert!(err.to_string().contains("ax_sep"), "{err}");
    let r = kernel.atom("R");
    let err = kernel.ax_repl(a, r).unwrap_err();
    assert!(err.to_string().contains("ax_repl"), "{err}");
    // The rejected set-theory calls did not poison the PA kernel.
    let refl = kernel.ax_eq_refl(a).expect("PA kernel remains usable");
    assert!(refl.is_closed());
}

#[test]
fn natural_script_terms_match_kernel_axiom_templates_exactly() {
    for theory in [Theory::Zf, Theory::Zfc] {
        let source = format!(
            "theory {}\nterm Sep = {}\nterm ReplPrem = {}\nterm ReplImg = {}\nterm P = λx. (x a ∈)\nterm R = λx. λy. (x y =)\nsep = ax_sep(a, $P)\nrepl = ax_repl(a, $R)\n",
            theory_decl(theory),
            SEP_SRC,
            REPL_PREM_SRC,
            REPL_IMG_SRC
        );
        let (mut kernel, execution) = run(&source, theory);

        let sep_t = intern_text(&mut kernel, &HashMap::new(), SEP_SRC);
        let repl_prem_t = intern_text(&mut kernel, &HashMap::new(), REPL_PREM_SRC);
        let repl_img_t = intern_text(&mut kernel, &HashMap::new(), REPL_IMG_SRC);
        let p_t = intern_text(&mut kernel, &HashMap::new(), "λx. (x a ∈)");
        let r_t = intern_text(&mut kernel, &HashMap::new(), "λx. λy. (x y =)");
        let a_t = intern_text(&mut kernel, &HashMap::new(), "a");

        let mut env = HashMap::new();
        env.insert("Sep".to_owned(), sep_t);
        env.insert("ReplPrem".to_owned(), repl_prem_t);
        env.insert("ReplImg".to_owned(), repl_img_t);
        env.insert("P".to_owned(), p_t);
        env.insert("R".to_owned(), r_t);

        let exists = kernel.consts().exists;
        let imp = kernel.consts().imp;

        // ax_sep(a, P) must be exactly ∃ (Sep a P).
        let sep_pred = kernel.app(sep_t, &[a_t, p_t]);
        let expected_sep = kernel.app(exists, &[sep_pred]);
        let actual_sep = step_prop(&execution, "sep");
        assert_eq!(actual_sep, expected_sep, "{theory:?}");
        assert_eq!(
            actual_sep,
            intern_text(&mut kernel, &env, "((a $P $Sep) ∃)"),
            "{theory:?}"
        );
        let (sep_head, sep_args) = kernel
            .as_app(actual_sep)
            .expect("ax_sep conclusion is an application");
        assert_eq!(kernel.atom_name(sep_head), "∃", "{theory:?}");
        assert_eq!(sep_args.len(), 1, "{theory:?}");
        assert_eq!(sep_args[0], sep_pred, "{theory:?}");

        // ax_repl(a, R) must be exactly (ReplPrem a R) → (ReplImg a R).
        let prem = kernel.app(repl_prem_t, &[a_t, r_t]);
        let img = kernel.app(repl_img_t, &[a_t, r_t]);
        let expected_repl = kernel.app(imp, &[prem, img]);
        let actual_repl = step_prop(&execution, "repl");
        assert_eq!(actual_repl, expected_repl, "{theory:?}");
        assert_eq!(
            actual_repl,
            intern_text(&mut kernel, &env, "((a $R $ReplPrem) (a $R $ReplImg) →)"),
            "{theory:?}"
        );
        let (repl_head, repl_args) = kernel
            .as_app(actual_repl)
            .expect("ax_repl conclusion is an application");
        assert_eq!(kernel.atom_name(repl_head), "→", "{theory:?}");
        assert_eq!(repl_args.len(), 2, "{theory:?}");
        assert_eq!(repl_args[0], prem, "{theory:?}");
        assert_eq!(repl_args[1], img, "{theory:?}");

        assert_eq!(
            execution.used_axioms,
            vec!["ax_repl".to_owned(), "ax_sep".to_owned()],
            "{theory:?}"
        );
    }
}

#[test]
fn zf_and_zfc_execute_z2_axioms_with_first_order_patterns() {
    let sep_terms = [
        ("SepMem", "λx. (x a ∈)"),
        ("SepEq", "λx. (x a =)"),
        ("SepAnd", "λx. ((x a ∈) (x b =) ∧)"),
        ("SepOr", "λx. ((x a ∈) (x b ∈) ∨)"),
        ("SepExists", "λx. ((λy. ((y x ∈) (y a ∈) ∧)) ∃)"),
        ("SepForall", "λx. ((λy. ((y x ∈) (y a ∈) →)) ∀)"),
        ("SepDiagonal", "λx. (x x =)"),
        ("SepFalse", "λx. False"),
        ("SepShadow", "λa. (a a ∈)"),
        ("SepRepeated", "λx. ((λx. ((x a ∈) (x b ∈) ∧)) ∃)"),
    ];
    let repl_terms = [
        ("ReplEq", "λx. λy. (x y =)"),
        ("ReplMem", "λx. λy. (x y ∈)"),
        ("ReplAnd", "λx. λy. ((x y ∈) (x a ∈) ∧)"),
        ("ReplOr", "λx. λy. ((x y =) (x a =) ∨)"),
        ("ReplExists", "λx. λy. ((λz. ((z x ∈) (z y ∈) ∧)) ∃)"),
        ("ReplForall", "λx. λy. ((λz. ((x z ∈) (y z ∈) →)) ∀)"),
        ("ReplRepeated", "λx. λy. ((λz. ((z x ∈) (z a ∈) ∧)) ∃)"),
        ("ReplShadow", "λx. λx. (x x ∈)"),
    ];

    for theory in [Theory::Zf, Theory::Zfc] {
        let mut source = format!("theory {}\n", theory_decl(theory));
        for (name, term) in sep_terms {
            source.push_str(&format!("term {name} = {term}\n"));
        }
        for (name, term) in repl_terms {
            source.push_str(&format!("term {name} = {term}\n"));
        }
        for (index, (name, _)) in sep_terms.iter().enumerate() {
            source.push_str(&format!("s{index} = ax_sep(a, ${name})\n"));
        }
        for (index, (name, _)) in repl_terms.iter().enumerate() {
            source.push_str(&format!("r{index} = ax_repl(a, ${name})\n"));
        }

        let (_, execution) = run(&source, theory);
        assert!(execution.conclusion.is_closed(), "{theory:?}");
        assert_eq!(
            execution.used_axioms,
            vec!["ax_repl".to_owned(), "ax_sep".to_owned()],
            "{theory:?}"
        );
        let expected_steps = sep_terms.len() + repl_terms.len();
        assert_eq!(execution.steps.len(), expected_steps, "{theory:?}");

        for index in 0..sep_terms.len() {
            let step = execution
                .steps
                .iter()
                .find(|step| step.name == format!("s{index}"))
                .unwrap_or_else(|| panic!("missing s{index} in {theory:?}"));
            assert_eq!(step.rule, "ax_sep", "{theory:?}");
            assert!(step.hypotheses.is_empty(), "{theory:?}");
            assert!(step.line > 0, "{theory:?}");
        }
        for index in 0..repl_terms.len() {
            let step = execution
                .steps
                .iter()
                .find(|step| step.name == format!("r{index}"))
                .unwrap_or_else(|| panic!("missing r{index} in {theory:?}"));
            assert_eq!(step.rule, "ax_repl", "{theory:?}");
            assert!(step.hypotheses.is_empty(), "{theory:?}");
            assert!(step.line > 0, "{theory:?}");
        }
        assert_eq!(
            execution.steps.last().unwrap().name,
            format!("r{}", repl_terms.len() - 1),
            "{theory:?}"
        );
    }
}

fn expect_step_error(
    source: &str,
    theory: Theory,
    line: usize,
    step: &str,
    rule: &str,
) -> zeta_syntax::ExecError {
    let script = parse_script(source).unwrap_or_else(|err| panic!("{source}: {err}"));
    let mut kernel = Kernel::with_theory(theory);
    let err = execute(&script, &mut kernel).unwrap_err();
    assert_eq!(err.line, line, "{source}: {err}");
    assert_eq!(err.step.as_deref(), Some(step), "{source}: {err}");
    assert_eq!(err.completed, 0, "{source}: {err}");
    assert!(
        err.message.contains(&format!("{rule}:")),
        "{source}: missing rule prefix: {err}"
    );
    err
}

#[test]
fn z2_invalid_patterns_and_types_fail_with_step_context_and_rule_prefix() {
    let cases = [
        (
            "opaque_predicate",
            "ax_sep",
            "theory zf\nbad = ax_sep(a, P)\n",
            2,
            "free parameter `P`",
        ),
        (
            "opaque_relation",
            "ax_repl",
            "theory zf\nbad = ax_repl(a, R)\n",
            2,
            "free parameter `R`",
        ),
        (
            "free_proposition",
            "ax_sep",
            "theory zf\nterm P = λx. ((x a ∈) q ∧)\nbad = ax_sep(a, $P)\n",
            3,
            "free parameter `q`",
        ),
        (
            "function_equality",
            "ax_sep",
            "theory zf\nterm P = λx. (I I =)\nbad = ax_sep(a, $P)\n",
            3,
            "not a first-order set-theory formula",
        ),
        (
            "residual_function",
            "ax_sep",
            "theory zf\nterm P = λx. (x (x f) ∈)\nbad = ax_sep(a, $P)\n",
            3,
            "free parameter `f`",
        ),
        (
            "unsupported_head",
            "ax_sep",
            "theory zf\nterm P = λx. (x a r)\nbad = ax_sep(a, $P)\n",
            3,
            "free parameter `r`",
        ),
        (
            "k_erased_bad_free_parameter",
            "ax_sep",
            "theory zf\nterm P = λx. ((x a ∈) q K)\nbad = ax_sep(a, $P)\n",
            3,
            "free parameter `q`",
        ),
        (
            "unresolved_equality_type",
            "ax_sep",
            "theory zf\nterm P = λx. (y y =)\nbad = ax_sep(a, $P)\n",
            3,
            "free parameter `y`",
        ),
        (
            "predicate_is_proposition",
            "ax_sep",
            "theory zf\nbad = ax_sep(a, (a a ∈))\n",
            2,
            "wrong sort",
        ),
        (
            "predicate_wrong_arity",
            "ax_sep",
            "theory zf\nbad = ax_sep(a, (λx. λy. (x y =)))\n",
            2,
            "wrong sort",
        ),
        (
            "relation_wrong_arity",
            "ax_repl",
            "theory zf\nbad = ax_repl(a, (λx. (x a ∈)))\n",
            2,
            "wrong sort",
        ),
        (
            "relation_is_proposition",
            "ax_repl",
            "theory zf\nbad = ax_repl(a, False)\n",
            2,
            "wrong sort",
        ),
        (
            "set_argument_is_predicate",
            "ax_sep",
            "theory zf\nbad = ax_sep((λx. (x a ∈)), (λx. (x a ∈)))\n",
            2,
            "wrong sort",
        ),
    ];
    for (name, rule, source, line, needle) in cases {
        let err = expect_step_error(source, Theory::Zf, line, "bad", rule);
        assert!(
            err.message.contains(needle),
            "{name}: expected `{needle}` in error: {err}"
        );
    }
}

#[test]
fn z2_mode_budget_overflow_fails_cleanly_with_rule_prefix() {
    let mut source = String::from("theory zf\nterm f0 = (a a ∈)\n");
    for level in 1..=14 {
        source.push_str(&format!(
            "term f{level} = ($f{} $f{} ∧)\n",
            level - 1,
            level - 1
        ));
    }
    source.push_str("term P = λx. $f14\nbad = ax_sep(a, $P)\n");
    let script = parse_script(&source).expect("script parses");
    let mut kernel = Kernel::with_theory(Theory::Zf);
    let err = execute(&script, &mut kernel).unwrap_err();
    assert_eq!(err.line, 18, "{err}");
    assert_eq!(err.step.as_deref(), Some("bad"), "{err}");
    assert_eq!(err.completed, 0, "{err}");
    assert!(err.message.contains("ax_sep:"), "{err}");
    assert!(err.message.contains("budget"), "{err}");
}

#[test]
fn rejected_z2_calls_roll_back_parameter_sorts_for_later_valid_steps() {
    let bad_scripts = [
        "theory zf\nbad = ax_sep(a, x)\n",
        "theory zf\nbad = ax_repl(a, x)\n",
    ];
    for bad_source in bad_scripts {
        let mut kernel = Kernel::with_theory(Theory::Zf);
        let bad = parse_script(bad_source).unwrap();
        let err = execute(&bad, &mut kernel).expect_err("opaque predicate must be rejected");
        assert_eq!(err.step.as_deref(), Some("bad"), "{bad_source}: {err}");

        // x was constrained to a predicate/relation sort by the failed call;
        // after rollback it can be used as a proposition, and a remains a Set.
        let good = parse_script(
            "theory zf\nterm P = λt. (t a ∈)\nh = assume(x)\nid = deduct(@h, x)\ns = ax_sep(a, $P)\n",
        )
        .unwrap();
        let execution = execute(&good, &mut kernel)
            .unwrap_or_else(|err| panic!("{bad_source}: rollback failed: {err}"));
        assert!(execution.conclusion.is_closed());
        assert!(execution.used_axioms.contains(&"ax_sep".to_owned()));
    }
}
