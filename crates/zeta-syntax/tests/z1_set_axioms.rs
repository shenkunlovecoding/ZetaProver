//! Z1 syntax/executor contract tests for the fixed set-theory axioms.

use std::collections::HashMap;

use zeta_core::{Kernel, TermId, Theory};
use zeta_syntax::rules::{rule_arity, rule_kind, rule_required_theory, RuleKind, AXIOMS};
use zeta_syntax::{execute, intern, parse_script, parse_term, rule_allowed_in, Execution};

const EMPTY_SRC: &str = "λe. ((λx. ((x e ∈) False →)) ∀)";
const EXT_SRC: &str = "λa. λb. ((λx. ((x a ∈) (x b ∈) =)) ∀)";
const PAIR_SRC: &str = "λa. λb. λp. ((λx. ((x p ∈) ((x a =) (x b =) ∨) =)) ∀)";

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
fn z1_axioms_are_advertised_with_theory_restrictions() {
    let expected = [
        (
            "ax_ext",
            2,
            "ax_ext(a, b)",
            "(∀x (x∈a ↔ x∈b)) → a=b (extensionality)",
        ),
        (
            "ax_empty",
            0,
            "ax_empty()",
            "∃e (∀x ¬(x∈e)) (empty set exists)",
        ),
        (
            "ax_pair",
            2,
            "ax_pair(a, b)",
            "∃p ∀x (x∈p ↔ (x=a ∨ x=b)) (pairing)",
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
fn z1_axiom_arities_parse_for_zero_and_two_arguments() {
    for source in [
        "theory zf\np = ax_empty()\n",
        "theory zf\np = ax_ext(a, b)\n",
        "theory zf\np = ax_pair(a, b)\n",
    ] {
        parse_script(source).unwrap_or_else(|err| panic!("{source}: {err}"));
    }

    let bad_calls = [
        ("ax_empty", 0, "theory zf\np = ax_empty(a)\n"),
        ("ax_ext", 2, "theory zf\np = ax_ext(a)\n"),
        ("ax_ext", 2, "theory zf\np = ax_ext(a, b, c)\n"),
        ("ax_pair", 2, "theory zf\np = ax_pair(a)\n"),
        ("ax_pair", 2, "theory zf\np = ax_pair(a, b, c)\n"),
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
fn pa_rejects_z1_axioms_with_theory_diagnostics() {
    let cases = [
        ("theory pa\nbad = ax_ext(a, b)\n", "ax_ext"),
        ("theory pa\nbad = ax_empty()\n", "ax_empty"),
        ("theory pa\nbad = ax_pair(a, b)\n", "ax_pair"),
    ];
    for (source, rule) in cases {
        let script = parse_script(source).unwrap();
        let err = execute(&script, &mut Kernel::new()).unwrap_err();
        assert_eq!(err.line, 2, "{rule}: {err}");
        assert_eq!(err.step.as_deref(), Some("bad"), "{rule}: {err}");
        assert!(
            err.message.contains(&format!("rule `{rule}`")),
            "{rule}: {err}"
        );
        assert!(
            err.message.contains("required theory ZF or ZFC"),
            "{rule}: {err}"
        );
        assert!(err.message.contains("actual theory PA"), "{rule}: {err}");
        assert_eq!(err.completed, 0, "{rule}: {err}");
    }
}

#[test]
fn zf_and_zfc_accept_z1_axioms_with_matching_script_templates() {
    for theory in [Theory::Zf, Theory::Zfc] {
        let source = format!(
            "theory {}\nempty = ax_empty()\next = ax_ext(a, b)\npair = ax_pair(a, b)\n",
            theory_decl(theory)
        );
        let (mut kernel, execution) = run(&source, theory);
        assert!(execution.conclusion.is_closed(), "{theory:?}");
        assert_eq!(
            execution.used_axioms,
            vec![
                "ax_empty".to_owned(),
                "ax_ext".to_owned(),
                "ax_pair".to_owned(),
            ],
            "{theory:?}"
        );

        let empty = intern_text(&mut kernel, &HashMap::new(), EMPTY_SRC);
        let ext = intern_text(&mut kernel, &HashMap::new(), EXT_SRC);
        let pair = intern_text(&mut kernel, &HashMap::new(), PAIR_SRC);
        let mut env = HashMap::new();
        env.insert("Empty".to_owned(), empty);
        env.insert("Ext".to_owned(), ext);
        env.insert("Pair".to_owned(), pair);

        let empty_expected = intern_text(&mut kernel, &env, "($Empty ∃)");
        assert_eq!(step_prop(&execution, "empty"), empty_expected, "{theory:?}");

        let ext_expected = intern_text(&mut kernel, &env, "((a b $Ext) (a b =) →)");
        let ext_prop = step_prop(&execution, "ext");
        assert_eq!(ext_prop, ext_expected, "{theory:?}");
        let (head, args) = kernel
            .as_app(ext_prop)
            .expect("ax_ext conclusion is an implication");
        let head_name = kernel.atom_name(head).to_owned();
        let arg_count = args.len();
        let premise_arg = args[0];
        assert_eq!(head_name, "→", "{theory:?}");
        assert_eq!(arg_count, 2, "{theory:?}");
        let ext_premise = intern_text(&mut kernel, &env, "(a b $Ext)");
        assert_eq!(premise_arg, ext_premise, "{theory:?}");

        let pair_expected = intern_text(&mut kernel, &env, "((a b $Pair) ∃)");
        assert_eq!(step_prop(&execution, "pair"), pair_expected, "{theory:?}");
    }
}

#[test]
fn z1_empty_template_folds_unfolds_and_generalizes() {
    let source = "
theory zf
term Empty = λe. ((λx. ((x e ∈) False →)) ∀)
term ConstEmpty = λz. ($Empty ∃)
empty = ax_empty()
h = assume_exists(@empty, e)
unfolded = unfold_pred(@h, $Empty, e)
folded = fold_pred(@unfolded, $Empty, e)
id = deduct(@folded, (e $Empty))
gen = generalize_as($ConstEmpty, z, @empty)
";
    let (kernel, execution) = run(source, Theory::Zf);
    assert!(execution.conclusion.is_closed());
    assert!(execution.used_axioms.contains(&"ax_empty".to_owned()));
    assert!(!execution.used_axioms.contains(&"ax_Phi".to_owned()));
    let unfolded_prop = execution
        .steps
        .iter()
        .rev()
        .find(|step| step.name.starts_with("unfolded#"))
        .expect("unfolded steps")
        .prop;
    assert_eq!(zeta_syntax::pretty(&kernel, unfolded_prop), "∀x. ¬(x ∈ e)");
    let folded_prop = execution
        .steps
        .iter()
        .rev()
        .find(|step| step.name.starts_with("folded#"))
        .expect("folded steps")
        .prop;
    assert_eq!(folded_prop, step_prop(&execution, "h"));
    let id_prop = execution
        .steps
        .iter()
        .find(|step| step.name == "id")
        .expect("id step")
        .prop;
    let (head, args) = kernel
        .as_app(id_prop)
        .expect("deduct yields an implication");
    assert_eq!(kernel.atom_name(head), "→");
    assert_eq!(args.len(), 2);
    assert_eq!(args[0], step_prop(&execution, "h"));
    assert_eq!(args[1], step_prop(&execution, "h"));
}

#[test]
fn z1_ext_template_unfolds_and_folds_against_the_kernel_premise() {
    let source = "
theory zf
term Ext = λa. λb. ((λx. ((x a ∈) (x b ∈) =)) ∀)
ext = ax_ext(a, b)
unfolded = unfold_pred(@ext, (a $Ext), b)
folded = fold_pred(@unfolded, (a $Ext), b)
";
    let (kernel, execution) = run(source, Theory::Zf);
    assert!(execution.conclusion.is_closed());
    assert!(execution.used_axioms.contains(&"ax_ext".to_owned()));
    let unfolded_prop = execution
        .steps
        .iter()
        .rev()
        .find(|step| step.name.starts_with("unfolded#"))
        .expect("unfolded steps")
        .prop;
    assert_eq!(
        zeta_syntax::pretty(&kernel, unfolded_prop),
        "(∀x. ((x ∈ a) = (x ∈ b)) → (a = b))"
    );
    assert_eq!(execution.conclusion.prop(), step_prop(&execution, "ext"));
}

#[test]
fn z1_pair_template_unfolds_and_folds_under_the_existential() {
    let source = "
theory zf
term Pair = λa. λb. λp. ((λx. ((x p ∈) ((x a =) (x b =) ∨) =)) ∀)
pair = ax_pair(a, b)
h = assume_exists(@pair, p)
unfolded = unfold_pred(@h, (a b $Pair), p)
folded = fold_pred(@unfolded, (a b $Pair), p)
id = deduct(@folded, (a b p $Pair))
";
    let (kernel, execution) = run(source, Theory::Zf);
    assert!(execution.conclusion.is_closed());
    assert!(execution.used_axioms.contains(&"ax_pair".to_owned()));
    let unfolded_prop = execution
        .steps
        .iter()
        .rev()
        .find(|step| step.name.starts_with("unfolded#"))
        .expect("unfolded steps")
        .prop;
    assert_eq!(
        zeta_syntax::pretty(&kernel, unfolded_prop),
        "∀x. ((x ∈ p) = ((x = a) ∨ (x = b)))"
    );
    let folded_prop = execution
        .steps
        .iter()
        .rev()
        .find(|step| step.name.starts_with("folded#"))
        .expect("folded steps")
        .prop;
    assert_eq!(folded_prop, step_prop(&execution, "h"));
}
