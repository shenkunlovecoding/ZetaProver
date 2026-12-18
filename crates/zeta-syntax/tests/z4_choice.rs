//! Z4 syntax/executor contract tests for the ZFC-only choice axiom.
//!
//! The trusted kernel builds `ax_choice(f)` and rejects it outside ZFC. These
//! untrusted front-end tests verify advertisement/classification, theory
//! diagnostics, arities, exact template matching, trace reporting, rollback and
//! import permission edges.

use std::collections::HashMap;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

use zeta_core::{Kernel, TermId, Theory};
use zeta_syntax::rules::{
    rule_allowed_in, rule_arity, rule_kind, rule_required_theory, RuleKind, AXIOMS,
};
use zeta_syntax::{execute, execute_with_base, intern, parse_script, parse_term, Execution};

const NONEMPTY_SRC: &str = "λf. ((λa. ((a f ∈) ((λx. (x a ∈)) ∃) →)) ∀)";
const DISJ_PAIR_SRC: &str = "λa. λb. ((a b =) (((λx. ((x a ∈) (x b ∈) ∧)) ∃) False →) ∨)";
const DISJOINT_SRC: &str = "λf. ((λa. ((a f ∈) ((λb. ((b f ∈) (a b $DisjPair) →)) ∀) →)) ∀)";
const PREM_SRC: &str = "λf. ((f $NonEmpty) (f $Disjoint) ∧)";
const SEL_SRC: &str = "λf. λc. ((λa. ((a f ∈) ((λx. (((x a ∈) (x c ∈) ∧) ((λy. (((y a ∈) (y c ∈) ∧) (y x =) →)) ∀) ∧)) ∃) →)) ∀)";

fn temp_dir(tag: &str) -> PathBuf {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let dir = std::env::temp_dir().join(format!(
        "zeta-z4-choice-{tag}-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn theory_decl(theory: Theory) -> &'static str {
    match theory {
        Theory::Pa => "pa",
        Theory::Zf => "zf",
        Theory::Zfc => "zfc",
    }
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
fn choice_rule_is_advertised_and_restricted_to_zfc() {
    let info = AXIOMS
        .iter()
        .find(|info| info.name == "ax_choice")
        .expect("ax_choice must be advertised");
    assert_eq!(info.arity, 1);
    assert_eq!(info.signature, "ax_choice(f)");
    assert_eq!(
        info.summary,
        "(NonEmpty(f) ∧ PairwiseDisjoint(f)) → ∃c ∀a∈f ∃!x (x∈a ∧ x∈c) (choice; ZFC only)"
    );
    assert_eq!(rule_arity("ax_choice"), Some(1));
    assert_eq!(rule_kind("ax_choice"), Some(RuleKind::Axiom));
    assert_eq!(rule_required_theory("ax_choice"), Some("ZFC"));
    assert!(!rule_allowed_in("ax_choice", Theory::Pa));
    assert!(!rule_allowed_in("ax_choice", Theory::Zf));
    assert!(rule_allowed_in("ax_choice", Theory::Zfc));
}

#[test]
fn pa_and_zf_script_calls_reject_choice_with_theory_diagnostics() {
    for (theory, actual) in [(Theory::Pa, "PA"), (Theory::Zf, "ZF")] {
        let source = format!("theory {}\nbad = ax_choice(f)\n", theory_decl(theory));
        let script = parse_script(&source).unwrap();
        let mut kernel = Kernel::with_theory(theory);
        let err = execute(&script, &mut kernel).unwrap_err();
        assert_eq!(err.line, 2, "{theory:?}: {err}");
        assert_eq!(err.step.as_deref(), Some("bad"), "{theory:?}: {err}");
        assert_eq!(err.completed, 0, "{theory:?}: {err}");
        assert!(
            err.message.contains("rule `ax_choice`"),
            "{theory:?}: {err}"
        );
        assert!(
            err.message.contains("required theory ZFC"),
            "{theory:?}: {err}"
        );
        assert!(
            err.message.contains(&format!("actual theory {actual}")),
            "{theory:?}: {err}"
        );

        // The rejected call leaves the kernel usable for later valid steps.
        let good_source = match theory {
            Theory::Pa => "theory pa\nok = ax_eq_refl(0)\n",
            Theory::Zf => "theory zf\nok = ax_eq_refl(f)\n",
            Theory::Zfc => unreachable!(),
        };
        let good = parse_script(good_source).unwrap();
        let execution = execute(&good, &mut kernel)
            .unwrap_or_else(|err| panic!("{theory:?}: kernel poisoned: {err}"));
        assert!(execution.conclusion.is_closed(), "{theory:?}");
        assert_eq!(execution.used_axioms, vec!["ax_eq_refl".to_owned()]);
    }
}

#[test]
fn choice_arity_parses_one_argument_and_rejects_zero_or_two() {
    parse_script("theory zfc\np = ax_choice(a)\n").expect("one argument parses");
    for source in [
        "theory zfc\np = ax_choice()\n",
        "theory zfc\np = ax_choice(a, b)\n",
    ] {
        let err = parse_script(source).expect_err(source);
        assert_eq!(err.line, 2, "{source}: {err}");
        assert!(
            err.message.contains("expects 1 argument"),
            "{source}: {err}"
        );
    }
}

#[test]
fn direct_kernel_choice_calls_are_rejected_outside_zfc() {
    for theory in [Theory::Pa, Theory::Zf] {
        let mut kernel = Kernel::with_theory(theory);
        let f = kernel.atom("f");
        let err = kernel.ax_choice(f).unwrap_err();
        assert!(err.to_string().contains("ax_choice"), "{theory:?}: {err}");
        let refl = kernel
            .ax_eq_refl(f)
            .unwrap_or_else(|err| panic!("{theory:?}: kernel poisoned: {err}"));
        assert!(refl.is_closed(), "{theory:?}");
    }
}

#[test]
fn natural_script_choice_terms_match_kernel_conclusion_exactly() {
    let source = format!(
        "theory zfc\nterm NonEmpty = {NONEMPTY_SRC}\nterm DisjPair = {DISJ_PAIR_SRC}\nterm Disjoint = {DISJOINT_SRC}\nterm Prem = {PREM_SRC}\nterm Sel = {SEL_SRC}\nchoice = ax_choice(f)\n"
    );
    let script = parse_script(&source).unwrap();
    let mut kernel = Kernel::with_theory(Theory::Zfc);
    let execution = execute(&script, &mut kernel).expect("choice script checks");
    let prop = step_prop(&execution, "choice");

    let nonempty_t = intern_text(&mut kernel, &HashMap::new(), NONEMPTY_SRC);
    let disj_pair_t = intern_text(&mut kernel, &HashMap::new(), DISJ_PAIR_SRC);
    let mut disjoint_env = HashMap::new();
    disjoint_env.insert("DisjPair".to_owned(), disj_pair_t);
    let disjoint_t = intern_text(&mut kernel, &disjoint_env, DISJOINT_SRC);
    let mut prem_env = HashMap::new();
    prem_env.insert("NonEmpty".to_owned(), nonempty_t);
    prem_env.insert("Disjoint".to_owned(), disjoint_t);
    let prem_t = intern_text(&mut kernel, &prem_env, PREM_SRC);
    let sel_t = intern_text(&mut kernel, &HashMap::new(), SEL_SRC);
    let mut env = HashMap::new();
    env.insert("Prem".to_owned(), prem_t);
    env.insert("Sel".to_owned(), sel_t);

    assert_eq!(
        prop,
        intern_text(&mut kernel, &env, "((f $Prem) ((f $Sel) ∃) →)")
    );
    let (head, args) = kernel
        .as_app(prop)
        .expect("ax_choice conclusion is an application");
    assert_eq!(kernel.atom_name(head), "→");
    assert_eq!(args.len(), 2);
}

#[test]
fn zfc_executes_choice_and_reports_sorted_deduplicated_used_axioms() {
    let source = "theory zfc\na = ax_choice(f)\nb = ax_choice(g)\ne = ax_empty()\n";
    let script = parse_script(source).unwrap();
    let mut kernel = Kernel::with_theory(Theory::Zfc);
    let execution = execute(&script, &mut kernel).expect("ZFC choice script checks");
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        execution.used_axioms,
        vec!["ax_choice".to_owned(), "ax_empty".to_owned()]
    );
    let rules: Vec<&str> = execution
        .steps
        .iter()
        .map(|step| step.rule.as_str())
        .collect();
    assert_eq!(rules, ["ax_choice", "ax_choice", "ax_empty"]);
    assert!(execution
        .steps
        .iter()
        .all(|step| step.hypotheses.is_empty()));
}

#[test]
fn failed_choice_call_rolls_back_and_preserves_earlier_steps() {
    let bad = parse_script("theory zfc\nbad = ax_choice((x a ∈))\n").unwrap();
    let mut kernel = Kernel::with_theory(Theory::Zfc);
    let err = execute(&bad, &mut kernel).expect_err("a proposition is not a set");
    assert_eq!(err.line, 2, "{err}");
    assert_eq!(err.step.as_deref(), Some("bad"), "{err}");
    assert!(err.message.contains("ax_choice:"), "{err}");

    // The failed call pinned x/a sorts while checking; after rollback x can be
    // used as a proposition and a as a Set argument in later valid steps.
    let good =
        parse_script("theory zfc\nh = assume(x)\nid = deduct(@h, x)\nc = ax_choice(a)\n").unwrap();
    let execution =
        execute(&good, &mut kernel).unwrap_or_else(|err| panic!("sort rollback failed: {err}"));
    assert!(execution.conclusion.is_closed());
    assert_eq!(execution.used_axioms, vec!["ax_choice".to_owned()]);

    // A failed later step preserves the earlier valid steps of the same script.
    let failing =
        parse_script("theory zfc\nok = ax_choice(f)\nbad = ax_choice((a a ∈))\n").unwrap();
    let mut kernel = Kernel::with_theory(Theory::Zfc);
    let err = execute(&failing, &mut kernel).unwrap_err();
    assert_eq!(err.line, 3, "{err}");
    assert_eq!(err.step.as_deref(), Some("bad"), "{err}");
    assert_eq!(err.completed, 1, "{err}");
    assert!(err.message.contains("ax_choice:"), "{err}");
    let continuation = parse_script("theory zfc\nlater = ax_choice(b)\n").unwrap();
    let execution = execute(&continuation, &mut kernel)
        .unwrap_or_else(|err| panic!("continuation after rejection failed: {err}"));
    assert!(execution.conclusion.is_closed());
    assert_eq!(execution.used_axioms, vec!["ax_choice".to_owned()]);
}

#[test]
fn zf_cannot_import_a_zfc_choice_script_but_zfc_can_use_a_zf_import() {
    let dir = temp_dir("import-edges");
    fs::write(
        dir.join("zfc_choice.zp"),
        "theory zfc\nchoice = ax_choice(f)\n",
    )
    .unwrap();
    let zf_root = parse_script("theory zf\nimport bad = \"zfc_choice.zp\"\n").unwrap();
    let mut zf_kernel = Kernel::with_theory(Theory::Zf);
    let err = execute_with_base(&zf_root, &mut zf_kernel, &dir)
        .expect_err("ZF -> ZFC import edge is forbidden");
    assert_eq!(err.line, 2, "{err}");
    assert_eq!(err.step.as_deref(), Some("import bad"), "{err}");
    assert_eq!(err.completed, 0, "{err}");
    assert!(err.message.contains("rule `import`"), "{err}");
    assert!(err.message.contains("required theory ZF"), "{err}");
    assert!(err.message.contains("actual theory ZFC"), "{err}");

    fs::write(dir.join("zf_only.zp"), "theory zf\nempty = ax_empty()\n").unwrap();
    let zfc_root = parse_script(
        "theory zfc\nimport zflib = \"zf_only.zp\"\nlifted = weaken(@zflib::empty, (a a ∈))\nchoice = ax_choice(f)\n",
    )
    .unwrap();
    let mut zfc_kernel = Kernel::with_theory(Theory::Zfc);
    let execution = execute_with_base(&zfc_root, &mut zfc_kernel, &dir)
        .expect("ZFC -> ZF import edge is allowed");
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        execution.used_axioms,
        vec![
            "ax_choice".to_owned(),
            "ax_empty".to_owned(),
            "ax_imp_1".to_owned(),
        ]
    );
    assert!(execution
        .steps
        .iter()
        .any(|step| step.name == "zflib::empty"));
    assert!(execution
        .steps
        .iter()
        .any(|step| step.name.starts_with("lifted")));
}
