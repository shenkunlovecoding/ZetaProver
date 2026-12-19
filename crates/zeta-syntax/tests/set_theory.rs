//! Z0 syntax/session/replay contract tests for theory-aware scripts.

use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use zeta_core::{Kernel, Theory};
use zeta_syntax::rules::{rule_required_theory, AXIOMS, INFERENCE_RULES, MACROS};
use zeta_syntax::{
    execute, execute_with_base, import_allowed, intern, intern_scoped, parse_script, parse_term,
    pretty, rule_allowed_in, theory_name, AtomScope, Session,
};

fn temp_dir(tag: &str) -> PathBuf {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let dir = std::env::temp_dir().join(format!(
        "zeta-set-syntax-{tag}-{}-{}",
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

fn run(source: &str, theory: Theory) -> (Kernel, zeta_syntax::Execution) {
    let script = parse_script(source).expect("script parses");
    let mut kernel = Kernel::with_theory(theory);
    let execution = execute(&script, &mut kernel).expect("script checks");
    (kernel, execution)
}

#[test]
fn theory_declarations_parse_and_default_to_pa() {
    let implicit = parse_script("a = ax_eq_refl(0)\n").unwrap();
    assert_eq!(implicit.theory, Theory::Pa);
    assert_eq!(implicit.theory_line, None);

    let zf = parse_script("# leading comment\n\ntheory zf\na = ax_eq_refl(P)\n").unwrap();
    assert_eq!(zf.theory, Theory::Zf);
    assert_eq!(zf.theory_line, Some(3));

    let zfc = parse_script("theory zfc\na = ax_eq_refl(P)\n").unwrap();
    assert_eq!(zfc.theory, Theory::Zfc);
    assert_eq!(zfc.theory_line, Some(1));

    let pa = parse_script("theory pa\na = ax_eq_refl(0)\n").unwrap();
    assert_eq!(pa.theory, Theory::Pa);
    assert_eq!(pa.theory_line, Some(1));

    // Header declarations may appear in either order, and explicit classical
    // is accepted (redundantly) in set theories.
    let ordered = parse_script("theory zf\nclassical\na = ax_eq_refl(P)\n").unwrap();
    assert!(ordered.classical);
    assert_eq!(ordered.theory, Theory::Zf);
    let ordered = parse_script("classical\ntheory zf\na = ax_eq_refl(P)\n").unwrap();
    assert!(ordered.classical);
    assert_eq!(ordered.theory, Theory::Zf);
    let ordered = parse_script("classical\ntheory pa\na = ax_eq_refl(0)\n").unwrap();
    assert!(ordered.classical);
    assert_eq!(ordered.theory, Theory::Pa);

    let duplicate_classical = parse_script("theory zfc\nclassical\nclassical\n").unwrap_err();
    assert!(duplicate_classical.message.contains("duplicate"));
}

#[test]
fn invalid_theory_declarations_are_rejected_with_a_line() {
    let cases: &[(&str, usize, &str)] = &[
        ("theory zf\ntheory zfc\n", 2, "duplicate"),
        ("theory set\n", 1, "unknown theory"),
        ("theory ZF\n", 1, "unknown theory"),
        ("theory\n", 1, "requires"),
        ("theory zf extra\n", 1, "exactly one"),
        (
            "a = ax_eq_refl(0)\ntheory zf\n",
            2,
            "before other statements",
        ),
        (
            "classical\na = ax_eq_refl(0)\ntheory zf\n",
            3,
            "before other statements",
        ),
        ("a = ax_eq_refl(0)\nclassical\n", 2, "first statement"),
    ];
    for (source, line, needle) in cases {
        let err = parse_script(source).expect_err(source);
        assert_eq!(err.line, *line, "{source}: {err}");
        assert!(err.message.contains(needle), "{source}: {err}");
    }
}

#[test]
fn old_pa_grammar_keeps_theory_as_an_ordinary_identifier() {
    let step_named = parse_script("theory = ax_eq_refl(0)\n").unwrap();
    assert_eq!(step_named.theory, Theory::Pa);
    assert_eq!(step_named.theory_line, None);
    assert_eq!(step_named.steps.len(), 1);
    assert_eq!(step_named.steps[0].name, "theory");
    let mut k = Kernel::new();
    assert_eq!(
        execute(&step_named, &mut k).unwrap().steps[0].name,
        "theory"
    );

    let step_named_no_space = parse_script("theory=ax_eq_refl(0)\n").unwrap();
    assert_eq!(step_named_no_space.theory, Theory::Pa);
    assert_eq!(step_named_no_space.steps[0].name, "theory");

    let late_step_named = parse_script("a = ax_eq_refl(0)\ntheory = ax_eq_refl(a)\n").unwrap();
    assert_eq!(late_step_named.theory, Theory::Pa);
    assert_eq!(late_step_named.steps.len(), 2);
    assert_eq!(late_step_named.steps[1].name, "theory");

    let term_named = parse_script("term theory = 0\na = ax_eq_refl($theory)\n").unwrap();
    assert_eq!(term_named.theory, Theory::Pa);
    assert_eq!(term_named.terms[0].name, "theory");
    let (_, execution) = run("term theory = 0\na = ax_eq_refl($theory)\n", Theory::Pa);
    assert!(execution.conclusion.is_closed());

    let rhs_atom = parse_script("a = ax_eq_refl(theory)\n").unwrap();
    assert_eq!(rhs_atom.theory, Theory::Pa);
    let term_rhs = parse_script("term t = theory\na = ax_eq_refl($t)\n").unwrap();
    assert_eq!(term_rhs.theory, Theory::Pa);
    let (_, execution) = run("term t = theory\na = ax_eq_refl($t)\n", Theory::Pa);
    assert!(execution.conclusion.is_closed());
}

#[test]
fn rule_theory_table_classifies_rules_and_import_edges() {
    let pa_only = [
        "ax_natp_0",
        "ax_natp_plus",
        "ax_plus_0",
        "ax_plus_succ",
        "ax_mul_0",
        "ax_mul_succ",
        "ax_succ_ne_zero",
        "ax_succ_injective",
        "ax_le_refl",
        "ax_lt_le_succ",
        "ax_not_lt_zero",
        "ax_sub_0",
        "ax_nat_ind",
        "ax_Phi",
        "nat_ind",
        "unfold_phi",
    ];
    for rule in pa_only {
        assert!(rule_allowed_in(rule, Theory::Pa), "{rule}");
        assert!(!rule_allowed_in(rule, Theory::Zf), "{rule}");
        assert!(!rule_allowed_in(rule, Theory::Zfc), "{rule}");
    }
    let common = [
        "mp",
        "congr",
        "forall_intro",
        "ex_elim",
        "ax_eq_refl",
        "ax_eq_sym",
        "ax_forall_inst",
        "ax_ex_intro",
        "ax_I",
        "ax_K",
        "ax_B",
        "ax_C",
        "ax_S",
        "ax_lem",
        "exists_intro",
        "ex_elim_infer",
        "generalize",
        "normalize",
    ];
    for rule in common {
        for theory in [Theory::Pa, Theory::Zf, Theory::Zfc] {
            assert!(rule_allowed_in(rule, theory), "{rule} in {theory:?}");
        }
    }
    for info in AXIOMS {
        if matches!(
            info.name,
            "ax_ext"
                | "ax_empty"
                | "ax_pair"
                | "ax_sep"
                | "ax_repl"
                | "ax_union"
                | "ax_power"
                | "ax_infinity"
                | "ax_foundation"
                | "ax_choice"
        ) {
            continue;
        }
        assert!(rule_allowed_in(info.name, Theory::Pa), "{}", info.name);
    }
    for info in INFERENCE_RULES {
        for theory in [Theory::Pa, Theory::Zf, Theory::Zfc] {
            assert!(rule_allowed_in(info.name, theory), "{}", info.name);
        }
    }
    for info in MACROS {
        assert!(rule_allowed_in(info.name, Theory::Pa), "{}", info.name);
    }
    // Set axioms (Z1-Z3) are advertised and restricted to ZF/ZFC.  Reserved
    // future entries still know which theory owns them.
    for rule in [
        "ax_ext",
        "ax_empty",
        "ax_pair",
        "ax_sep",
        "ax_repl",
        "ax_union",
        "ax_power",
        "ax_infinity",
        "ax_foundation",
    ] {
        assert!(!rule_allowed_in(rule, Theory::Pa), "{rule}");
        assert!(rule_allowed_in(rule, Theory::Zf), "{rule}");
        assert!(rule_allowed_in(rule, Theory::Zfc), "{rule}");
        assert_eq!(rule_required_theory(rule), Some("ZF or ZFC"), "{rule}");
    }
    assert!(!rule_allowed_in("ax_choice", Theory::Zf));
    assert!(rule_allowed_in("ax_choice", Theory::Zfc));
    assert!(!rule_allowed_in("ax_choice", Theory::Pa));
    assert_eq!(rule_required_theory("ax_choice"), Some("ZFC"));

    for caller in [Theory::Pa, Theory::Zf, Theory::Zfc] {
        for imported in [Theory::Pa, Theory::Zf, Theory::Zfc] {
            let expected = matches!(
                (caller, imported),
                (Theory::Pa, Theory::Pa)
                    | (Theory::Zf, Theory::Zf)
                    | (Theory::Zfc, Theory::Zf)
                    | (Theory::Zfc, Theory::Zfc)
            );
            assert_eq!(import_allowed(caller, imported), expected);
        }
    }
}

#[test]
fn root_theory_mismatch_is_rejected_before_mutation_and_session_constructors_default_to_pa() {
    let zf = parse_script("theory zf\na = ax_eq_refl(P)\n").unwrap();
    let mut kernel = Kernel::new();
    let err = execute(&zf, &mut kernel).unwrap_err();
    assert_eq!(err.line, 1);
    assert!(err.step.is_none());
    assert!(err.completed == 0);
    assert!(err.message.contains("theory mismatch"), "{err}");
    assert!(err.message.contains("ZF"), "{err}");
    assert!(err.message.contains("PA"), "{err}");

    let zf_after_comment = parse_script("# comment\ntheory zf\na = ax_eq_refl(P)\n").unwrap();
    let err = execute(&zf_after_comment, &mut kernel).unwrap_err();
    assert_eq!(err.line, 2);
    assert!(err.step.is_none());
    assert!(err.message.contains("theory mismatch"), "{err}");
    // The rejected root script did not mutate the PA kernel.
    let pa = parse_script("a = ax_eq_refl(0)\n").unwrap();
    assert!(execute(&pa, &mut kernel).is_ok());

    let implicit_pa = parse_script("a = ax_eq_refl(0)\n").unwrap();
    let err = execute(&implicit_pa, &mut Kernel::with_theory(Theory::Zf)).unwrap_err();
    assert_eq!(err.line, 1);
    assert!(err.step.is_none());
    assert!(err.message.contains("theory mismatch"), "{err}");
    assert!(err.message.contains("PA"), "{err}");
    assert!(err.message.contains("ZF"), "{err}");

    assert_eq!(Session::new().kernel().theory(), Theory::Pa);
    assert_eq!(Session::with_gvn().kernel().theory(), Theory::Pa);
    assert_eq!(
        Session::with_theory(Theory::Zf).kernel().theory(),
        Theory::Zf
    );
    assert_eq!(
        Session::with_theory_gvn(Theory::Zfc).kernel().theory(),
        Theory::Zfc
    );
    let mut session = Session::with_theory(Theory::Zf);
    assert!(session.check(&zf, Path::new(".")).is_ok());
    let err = session.check(&implicit_pa, Path::new(".")).unwrap_err();
    assert!(err.message.contains("theory mismatch"), "{err}");
}

#[test]
fn set_theory_proves_forall_exists_reflexivity() {
    let source = "
theory zf
term p = (= x C)
refl = ax_eq_refl(x)
ex = exists_intro($p, x, @refl)
goal = generalize(x, @ex)
";
    let (kernel, execution) = run(source, Theory::Zf);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        pretty(&kernel, execution.conclusion.prop()),
        "∀x. ∃y. (y = x)"
    );
    assert!(execution.used_axioms.contains(&"ax_ex_intro".to_owned()));
    assert!(!execution.used_axioms.contains(&"ax_Phi".to_owned()));
}

#[test]
fn set_theory_proves_forall_exists_membership_implication() {
    let source = "
theory zf
term p = (λy. ((x y ∈) (x y ∈) →))
h = assume((x x ∈))
id = deduct(@h, (x x ∈))
ex = exists_intro($p, x, @id)
goal = generalize(x, @ex)
";
    let (kernel, execution) = run(source, Theory::Zf);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        pretty(&kernel, execution.conclusion.prop()),
        "∀x. ∃y. ((x ∈ y) → (x ∈ y))"
    );
    assert!(!execution.used_axioms.contains(&"ax_Phi".to_owned()));
    assert!(!kernel.rpn(execution.conclusion.prop()).contains('Φ'));

    // The same common-logic proof is valid in ZFC.
    let zfc_source = source.replacen("theory zf", "theory zfc", 1);
    let (_, zfc_execution) = run(&zfc_source, Theory::Zfc);
    assert!(zfc_execution.conclusion.is_closed());
    assert_eq!(zfc_execution.used_axioms, execution.used_axioms);
}

#[test]
fn set_theory_eliminates_and_reintroduces_the_existential() {
    let source = "
theory zf
term p = (∈ a C)
term ex_a = ($p ∃)
term p_x = (x $p)
h_ex = assume($ex_a)
h_px = assume($p_x)
intro = ax_ex_intro($p, x)
new_ex = mp(@h_px, @intro)
body = deduct(@new_ex, $p_x)
elim = ex_elim($p, x, $ex_a, @h_ex, @body)
goal = deduct(@elim, $ex_a)
check ($ex_a $ex_a →)
";
    let (kernel, execution) = run(source, Theory::Zf);
    assert!(execution.conclusion.is_closed());
    assert_eq!(
        pretty(&kernel, execution.conclusion.prop()),
        "(∃x. (x ∈ a) → ∃x. (x ∈ a))"
    );
    let rules: Vec<&str> = execution.steps.iter().map(|s| s.rule.as_str()).collect();
    assert!(rules.contains(&"ax_ex_intro"));
    assert!(rules.contains(&"ex_elim"));
    assert!(!rules.contains(&"ax_Phi"));
    assert!(execution.used_axioms.contains(&"ax_ex_intro".to_owned()));
}

#[test]
fn set_theory_rejects_pa_rules_with_theory_diagnostics() {
    let script = parse_script("theory zf\nbad = ax_natp_0()\n").unwrap();
    let err = execute(&script, &mut Kernel::with_theory(Theory::Zf)).unwrap_err();
    assert_eq!(err.line, 2);
    assert_eq!(err.step.as_deref(), Some("bad"), "{err}");
    assert!(err.message.contains("ax_natp_0"), "{err}");
    assert!(err.message.contains("required theory PA"), "{err}");
    assert!(err.message.contains("actual theory ZF"), "{err}");

    let script = parse_script("theory zf\nbad = nat_ind(P, @a, @b)\n").unwrap();
    let err = execute(&script, &mut Kernel::with_theory(Theory::Zf)).unwrap_err();
    assert!(err.message.contains("nat_ind"), "{err}");
    assert!(err.message.contains("required theory PA"), "{err}");
    assert!(err.message.contains("actual theory ZF"), "{err}");

    let script = parse_script("theory zfc\nbad = ax_plus_0()\n").unwrap();
    let err = execute(&script, &mut Kernel::with_theory(Theory::Zfc)).unwrap_err();
    assert!(err.message.contains("ax_plus_0"), "{err}");
    assert!(err.message.contains("required theory PA"), "{err}");
    assert!(err.message.contains("actual theory ZFC"), "{err}");
}

#[test]
fn set_theory_rejects_disabled_nat_and_phi_constants() {
    for source in [
        "theory zf\nbad = ax_eq_refl(0)\n",
        "theory zf\nbad = ax_eq_refl((0 succ))\n",
        "theory zf\nbad = ax_eq_refl(Φ)\n",
        "theory zfc\nbad = ax_eq_refl(0)\n",
    ] {
        let script = parse_script(source).unwrap();
        let mut kernel = Kernel::with_theory(script.theory);
        let err = execute(&script, &mut kernel).expect_err(source);
        assert_eq!(err.line, 2, "{source}: {err}");
        assert_eq!(err.step.as_deref(), Some("bad"), "{source}: {err}");
    }
}

#[test]
fn set_theory_rejects_propositions_and_functions_as_sets() {
    let prop_as_set = "theory zf\nbad = ax_ex_intro((λy. ((y y =))), False)\n";
    let script = parse_script(prop_as_set).unwrap();
    let err = execute(&script, &mut Kernel::with_theory(Theory::Zf)).unwrap_err();
    assert_eq!(err.step.as_deref(), Some("bad"));
    assert!(
        err.message.contains("ill-sorted") || err.message.contains("sort"),
        "{err}"
    );

    let function_as_set = "theory zf\nbad = ax_ex_intro((λy. ((y y =))), I)\n";
    let script = parse_script(function_as_set).unwrap();
    let err = execute(&script, &mut Kernel::with_theory(Theory::Zf)).unwrap_err();
    assert_eq!(err.step.as_deref(), Some("bad"));
    assert!(
        err.message.contains("ill-sorted") || err.message.contains("sort"),
        "{err}"
    );
}

#[test]
fn set_theory_enforces_witness_freshness_in_hypotheses_and_conclusion() {
    let conclusion_contains = "
theory zf
term p = (λy. ((y y =)))
term px = (x $p)
term q = (b b =)
a_refl = ax_eq_refl(a)
e = exists_intro($p, a, @a_refl)
h_px = assume($px)
body = deduct(@h_px, $px)
bad = ex_elim($p, x, $px, @e, @body)
";
    let script = parse_script(conclusion_contains).unwrap();
    let err = execute(&script, &mut Kernel::with_theory(Theory::Zf)).unwrap_err();
    assert_eq!(err.step.as_deref(), Some("bad"));
    assert!(err.message.contains("eigenparameter"), "{err}");

    let hypothesis_contains = "
theory zf
term p = (λy. ((y y =)))
term px = (x $p)
term q = (b b =)
a_refl = ax_eq_refl(a)
e = exists_intro($p, a, @a_refl)
body = assume(($px $q →))
bad = ex_elim($p, x, $q, @e, @body)
";
    let script = parse_script(hypothesis_contains).unwrap();
    let err = execute(&script, &mut Kernel::with_theory(Theory::Zf)).unwrap_err();
    assert_eq!(err.step.as_deref(), Some("bad"), "{err}");
    assert!(err.message.contains("eigenparameter"), "{err}");

    let forall_hypothesis = "
theory zf
term p = (λy. ((y y ∈)))
h = assume((x x ∈))
open = fold_pred(@h, $p, x)
bad = forall_intro($p, x, @open)
";
    let script = parse_script(forall_hypothesis).unwrap();
    let err = execute(&script, &mut Kernel::with_theory(Theory::Zf)).unwrap_err();
    assert_eq!(err.step.as_deref(), Some("bad"));
    assert!(err.message.contains("eigenparameter"), "{err}");
}

#[test]
fn failed_set_sort_inference_rolls_back_parameter_sorts() {
    let mut kernel = Kernel::with_theory(Theory::Zf);
    // This forces x : Prop and then fails because I is not a proposition.
    let bad = parse_script("theory zf\nbad = ax_imp_1(x, I)\n").unwrap();
    assert!(execute(&bad, &mut kernel).is_err());
    // If the failed transaction leaked x : Prop, using x as a Set member would
    // fail below.
    let good = parse_script("theory zf\nh = assume((x x ∈))\nid = deduct(@h, (x x ∈))\n").unwrap();
    let execution = execute(&good, &mut kernel).expect("x is still free to be a Set");
    assert!(execution.conclusion.is_closed());
}

#[test]
fn cross_kernel_theorems_are_rejected() {
    let mut first = Kernel::with_theory(Theory::Zf);
    let a1 = first.atom("a");
    let theorem = first.ax_eq_refl(a1).unwrap();
    let mut second = Kernel::with_theory(Theory::Zf);
    let a2 = second.atom("a");
    let refl = second.ax_eq_refl(a2).unwrap();
    let err = second.mp(&theorem, &refl).unwrap_err();
    assert!(
        err.to_string().contains("different kernel"),
        "unexpected error: {err}"
    );
}

#[test]
fn import_edge_table_matches_theory_contract() {
    let dir = temp_dir("import-edges");
    for child in [Theory::Pa, Theory::Zf, Theory::Zfc] {
        fs::write(
            dir.join(format!("child_{}.zp", theory_decl(child))),
            format!("theory {}\na = ax_eq_refl(P)\n", theory_decl(child)),
        )
        .unwrap();
    }
    for caller in [Theory::Pa, Theory::Zf, Theory::Zfc] {
        for child in [Theory::Pa, Theory::Zf, Theory::Zfc] {
            let source = format!(
                "theory {}\nimport c = \"child_{}.zp\"\n",
                theory_decl(caller),
                theory_decl(child)
            );
            let script = parse_script(&source).unwrap();
            let mut kernel = Kernel::with_theory(caller);
            let outcome = execute_with_base(&script, &mut kernel, &dir);
            if import_allowed(caller, child) {
                let execution =
                    outcome.unwrap_or_else(|err| panic!("{caller:?}->{child:?}: {err}"));
                assert!(execution.conclusion.is_closed());
                assert!(execution.used_axioms.contains(&"ax_eq_refl".to_owned()));
            } else {
                let err = outcome.expect_err("forbidden edge must fail");
                assert_eq!(err.line, 2);
                assert!(err.step.as_deref().unwrap().starts_with("import c"));
                assert_eq!(err.completed, 0);
                assert!(err.message.contains("rule `import`"), "{err}");
                assert!(err.message.contains("required theory"), "{err}");
                assert!(err.message.contains("actual theory"), "{err}");
                assert!(err.message.contains(theory_name(caller)), "{err}");
                assert!(err.message.contains(theory_name(child)), "{err}");
            }
        }
    }
}

#[test]
fn prewarmed_cache_does_not_bypass_import_edge_validation() {
    let dir = temp_dir("prewarm-edge");
    fs::write(
        dir.join("zfc_leaf.zp"),
        "theory zfc\nleaf = ax_eq_refl(P)\n",
    )
    .unwrap();
    fs::write(
        dir.join("zf_wrapper.zp"),
        "theory zf\nimport leaf = \"zfc_leaf.zp\"\n",
    )
    .unwrap();
    let source = r#"
theory zfc
import direct = "zfc_leaf.zp"
import wrapped = "zf_wrapper.zp"
"#;
    let script = parse_script(source).unwrap();
    let mut session = Session::with_theory(Theory::Zfc);
    let err = session
        .check(&script, &dir)
        .expect_err("ZF->ZFC edge is forbidden");
    assert_eq!(err.step.as_deref(), Some("import wrapped"));
    assert!(err.message.contains("rule `import`"), "{err}");
    assert!(err.message.contains("required theory ZF"), "{err}");
    assert!(err.message.contains("actual theory ZFC"), "{err}");
    // The direct allowed import warmed the ZFC->ZFC cache entry before the
    // forbidden nested edge was reached.
    assert!(session.cached_imports() >= 1);
}

#[test]
fn nested_import_permission_uses_the_current_source_theory() {
    let dir = temp_dir("nested-permission");
    fs::write(dir.join("zf_leaf.zp"), "theory zf\nleaf = ax_eq_refl(P)\n").unwrap();
    fs::write(
        dir.join("zf_wrapper.zp"),
        "theory zf\nimport leaf = \"zf_leaf.zp\"\n",
    )
    .unwrap();
    let root = parse_script("theory zfc\nimport wrapped = \"zf_wrapper.zp\"\n").unwrap();
    let mut session = Session::with_theory(Theory::Zfc);
    let execution = session
        .check(&root, &dir)
        .expect("ZFC -> ZF -> ZF is allowed");
    assert!(execution.conclusion.is_closed());
    assert!(execution.used_axioms.contains(&"ax_eq_refl".to_owned()));
}

#[test]
fn import_cache_key_includes_declared_theory_and_caller_permission() {
    let dir = temp_dir("theory-cache-key");
    fs::write(dir.join("leaf.zp"), "theory zf\nleaf = ax_eq_refl(P)\n").unwrap();
    fs::write(
        dir.join("wrapper.zp"),
        "theory zf\nimport leaf = \"leaf.zp\"\n",
    )
    .unwrap();
    let both = parse_script(
        r#"theory zfc
import l = "leaf.zp"
import w = "wrapper.zp"
import again = "wrapper.zp""#,
    )
    .unwrap();
    let mut session = Session::with_theory(Theory::Zfc);
    for _ in 0..2 {
        let execution = session.check(&both, &dir).unwrap();
        assert_eq!(session.cached_imports(), 2);
        let cached: Vec<_> = execution
            .steps
            .iter()
            .filter(|s| s.rule.starts_with("import/cached/"))
            .map(|s| s.name.as_str())
            .collect();
        // The ZF wrapper must replay the leaf under ZF permissions, even
        // after the direct ZFC import. Only the duplicate wrapper can hit.
        assert_eq!(cached, ["again::leaf::leaf"]);
    }

    let dir_pa = temp_dir("classical-cache-key");
    let leaf = dir_pa.join("leaf.zp");
    fs::write(&leaf, "classical\nleaf = ax_lem(P)").unwrap();
    let mut pa = Session::new();
    pa.check(
        &parse_script(
            r#"classical
import l = "leaf.zp""#,
        )
        .unwrap(),
        &dir_pa,
    )
    .unwrap();
    let plain = parse_script(r#"import l = "leaf.zp""#).unwrap();
    assert!(pa
        .check(&plain, &dir_pa)
        .unwrap_err()
        .message
        .contains("classical"));
    fs::write(&leaf, "leaf = ax_eq_refl(P)").unwrap();
    let bound = parse_script(
        r#"import a = "leaf.zp" (P := 0)
import b = "leaf.zp" (P := (0 succ))"#,
    )
    .unwrap();
    let result = pa.check(&bound, &dir_pa).unwrap();
    assert_ne!(result.steps[0].prop, result.steps[1].prop);
    assert_eq!(pa.cached_imports(), 2);
}

#[test]
fn imports_restore_sorts_on_every_check_even_after_failure() {
    let dir = temp_dir("session-sort");
    fs::write(dir.join("nat.zp"), "h = ax_le_refl(x)").unwrap();
    let warm = parse_script(r#"import m = "nat.zp""#).unwrap();
    let invalid = parse_script(
        r#"import m = "nat.zp"
p = assume($m::x)
q = deduct(@p, $m::x)"#,
    )
    .unwrap();
    for mut session in [Session::new(), Session::with_gvn()] {
        for _ in 0..2 {
            let err = session.check(&invalid, &dir).unwrap_err();
            assert!(err.message.contains("sort mismatch"), "{err}");
            session.check(&warm, &dir).unwrap();
        }
    }
}

#[test]
fn session_rereads_transitive_dependencies() {
    let dir = temp_dir("session-transitive");
    fs::write(dir.join("nat.zp"), r#"import l = "leaf.zp""#).unwrap();
    let leaf = dir.join("leaf.zp");
    let script = parse_script(
        r#"import m = "nat.zp"
check (0 0 =)"#,
    )
    .unwrap();
    let mut session = Session::new();
    fs::write(&leaf, "p = ax_eq_refl(0)").unwrap();
    session.check(&script, &dir).unwrap();
    fs::write(&leaf, "p = ax_eq_refl(I)").unwrap();
    assert!(session
        .check(&script, &dir)
        .unwrap_err()
        .message
        .contains("check failed"));
}

#[cfg(unix)]
#[test]
fn linked_modules_resolve_dependencies_from_each_import_directory() {
    let dir = temp_dir("links");
    let a = dir.join("a");
    let b = dir.join("b");
    fs::create_dir_all(&a).unwrap();
    fs::create_dir_all(&b).unwrap();
    fs::write(a.join("m.zp"), r#"import l = "leaf.zp""#).unwrap();
    std::os::unix::fs::symlink(a.join("m.zp"), b.join("m.zp")).unwrap();
    fs::write(a.join("leaf.zp"), "p = ax_eq_refl(0)").unwrap();
    fs::write(b.join("leaf.zp"), "p = ax_eq_refl(I)").unwrap();
    let root = parse_script(
        r#"import a = "a/m.zp"
import b = "b/m.zp"
check (I I =)"#,
    )
    .unwrap();
    Session::new().check(&root, &dir).unwrap();
}

#[test]
fn set_theories_default_to_classical_and_preserve_pa_gating() {
    let zf = parse_script("theory zf\nlem = ax_lem((a a ∈))\n").unwrap();
    let execution = execute(&zf, &mut Kernel::with_theory(Theory::Zf)).unwrap();
    assert!(execution.conclusion.is_closed());
    assert!(execution.used_axioms.contains(&"ax_lem".to_owned()));

    let zf_explicit = parse_script("theory zfc\nclassical\nlem = ax_lem((a a ∈))\n").unwrap();
    execute(&zf_explicit, &mut Kernel::with_theory(Theory::Zfc)).unwrap();
    let zf_explicit = parse_script("classical\ntheory zf\nlem = ax_lem((a a ∈))\n").unwrap();
    execute(&zf_explicit, &mut Kernel::with_theory(Theory::Zf)).unwrap();

    let pa = parse_script("theory pa\nlem = ax_lem((a a =))\n").unwrap();
    let err = execute(&pa, &mut Kernel::new()).unwrap_err();
    assert!(err.message.contains("classical"), "{err}");
    let pa_classical = parse_script("classical\ntheory pa\nlem = ax_lem((a a =))\n").unwrap();
    execute(&pa_classical, &mut Kernel::new()).unwrap();

    let dir = temp_dir("classical-imports");
    fs::write(
        dir.join("pa_lem.zp"),
        "classical\ntheory pa\nlem = ax_lem((a a =))\n",
    )
    .unwrap();
    fs::write(dir.join("zf_lem.zp"), "theory zf\nlem = ax_lem((a a ∈))\n").unwrap();
    let pa_parent = parse_script("theory pa\nimport l = \"pa_lem.zp\"\n").unwrap();
    let err = execute_with_base(&pa_parent, &mut Kernel::new(), &dir).unwrap_err();
    assert!(err.message.contains("classical"), "{err}");
    let pa_parent_classical =
        parse_script("classical\ntheory pa\nimport l = \"pa_lem.zp\"\n").unwrap();
    execute_with_base(&pa_parent_classical, &mut Kernel::new(), &dir).unwrap();

    let zf_parent = parse_script("theory zf\nimport l = \"zf_lem.zp\"\n").unwrap();
    let execution = execute_with_base(&zf_parent, &mut Kernel::with_theory(Theory::Zf), &dir)
        .expect("set theories allow classical imports by default");
    assert!(execution.used_axioms.contains(&"ax_lem".to_owned()));
    let zfc_parent = parse_script("theory zfc\nimport l = \"zf_lem.zp\"\n").unwrap();
    let execution = execute_with_base(&zfc_parent, &mut Kernel::with_theory(Theory::Zfc), &dir)
        .expect("ZFC may import a classical ZF module");
    assert!(execution.used_axioms.contains(&"ax_lem".to_owned()));
}

#[test]
fn used_axioms_are_sorted_deduplicated_and_include_macro_traces() {
    let source = "
theory pa
b = ax_eq_refl(0)
w = weaken(@b, (0 0 =))
hf = assume(False)
ef = exfalso(@hf, (0 0 =))
closed = deduct(@ef, False)
";
    let (_, execution) = run(source, Theory::Pa);
    assert_eq!(
        execution.used_axioms,
        vec![
            "ax_eq_refl".to_owned(),
            "ax_false_elim".to_owned(),
            "ax_imp_1".to_owned(),
        ]
    );
    assert!(!execution.used_axioms.iter().any(|rule| rule == "mp"));
    assert!(!execution.used_axioms.iter().any(|rule| rule == "weaken"));
    assert!(!execution.used_axioms.iter().any(|rule| rule == "exfalso"));
}

#[test]
fn used_axioms_merge_transitive_cached_and_beta_dependencies_and_survive_gvn() {
    let dir = temp_dir("used-axioms");
    fs::write(dir.join("leaf.zp"), "theory pa\nleaf = ax_eq_refl(0)\n").unwrap();
    fs::write(
        dir.join("mid.zp"),
        "theory pa\nimport leaf = \"leaf.zp\"\nmid = weaken(@leaf::leaf, (0 0 =))\n",
    )
    .unwrap();
    let root = parse_script(
        "theory pa\nimport first = \"mid.zp\"\nimport second = \"mid.zp\"\ndirect = ax_iff_intro((0 0 =), (0 0 =))\n",
    )
    .unwrap();
    let mut session = Session::new();
    let first = session.check(&root, &dir).unwrap();
    assert!(first.steps.iter().any(|s| s.rule.contains("cached")));
    assert_eq!(
        first.used_axioms,
        vec![
            "ax_eq_refl".to_owned(),
            "ax_iff_intro".to_owned(),
            "ax_imp_1".to_owned(),
        ]
    );
    let second = session.check(&root, &dir).unwrap();
    assert_eq!(second.used_axioms, first.used_axioms);

    // Beta import normalization traces contribute their own axioms.
    let beta_dir = temp_dir("used-axioms-beta");
    fs::write(
        beta_dir.join("leaf.zp"),
        "theory pa\nvalue = ax_eq_refl(P)\n",
    )
    .unwrap();
    let beta_root = parse_script("theory pa\nimport b = \"leaf.zp\" (P := beta((0 I)))\n").unwrap();
    let beta = execute_with_base(&beta_root, &mut Kernel::new(), &beta_dir).unwrap();
    assert!(beta.used_axioms.contains(&"ax_eq_refl".to_owned()));
    assert!(beta.used_axioms.contains(&"ax_I".to_owned()));

    let source = "
theory pa
a = ax_eq_refl(0)
b = ax_eq_refl(0)
w = weaken(@a, (0 0 =))
";
    let script = parse_script(source).unwrap();
    let mut plain = Kernel::new();
    let plain_exec = execute(&script, &mut plain).unwrap();
    let mut gvn = Kernel::new();
    gvn.enable_gvn();
    let gvn_exec = execute(&script, &mut gvn).unwrap();
    assert!(gvn.gvn_stats().map(|s| s.hits).unwrap_or(0) > 0);
    assert_eq!(plain_exec.used_axioms, gvn_exec.used_axioms);
    assert_eq!(
        gvn_exec.used_axioms,
        vec!["ax_eq_refl".to_owned(), "ax_imp_1".to_owned()]
    );
}

#[test]
fn membership_constant_and_pa_parameter_resolution() {
    // In set theories the token ∈ resolves to the kernel's membership constant
    // and displays infix.
    let mut zf = Kernel::with_theory(Theory::Zf);
    let env = HashMap::new();
    let mem_term = intern(&mut zf, &env, &parse_term("(x a ∈)").unwrap()).unwrap();
    let (head, _) = zf.as_app(mem_term).unwrap();
    assert_eq!(Some(head), zf.as_atom(zf.consts().mem));
    let eq_term = intern(&mut zf, &env, &parse_term("((x a ∈) (x a ∈) =)").unwrap()).unwrap();
    assert_eq!(pretty(&zf, eq_term), "((x ∈ a) = (x ∈ a))");

    // In PA the same token is an ordinary parameter.
    let mut pa = Kernel::new();
    let pa_atom = intern(&mut pa, &env, &parse_term("∈").unwrap()).unwrap();
    assert_eq!(pa.rpn(pa_atom), "∈");
    let (_, execution) = run("theory pa\nr = ax_eq_refl(∈)\n", Theory::Pa);
    assert!(execution.conclusion.is_closed());

    // Import scopes follow the same `is_constant_name` split: in a set theory
    // `∈` stays the fixed membership constant; in PA a scoped import resolves
    // it as an ordinary private parameter.
    let mut zf_scope = AtomScope::scoped_module("m", "digest");
    let zf_mem = intern_scoped(&mut zf, &env, &mut zf_scope, &parse_term("∈").unwrap()).unwrap();
    assert_eq!(zf_mem, zf.consts().mem);
    assert!(zf_scope.bindings().is_empty());

    let mut pa_scope = AtomScope::scoped_module("m", "digest");
    let pa_param = intern_scoped(&mut pa, &env, &mut pa_scope, &parse_term("∈").unwrap()).unwrap();
    assert_ne!(pa_param, pa.consts().mem);
    assert!(pa_scope.bindings().contains_key("∈"));
}

#[test]
fn bracket_abstraction_in_set_mode_avoids_phi_and_keeps_eta() {
    let mut kernel = Kernel::with_theory(Theory::Zf);
    let env = HashMap::new();
    let p = intern(
        &mut kernel,
        &env,
        &parse_term("λx. ((x x =) (x x =) →)").unwrap(),
    )
    .unwrap();
    assert!(!kernel.rpn(p).contains('Φ'));
    let q = intern(&mut kernel, &env, &parse_term("λx. (x x =)").unwrap()).unwrap();
    assert!(!kernel.rpn(q).contains('Φ'));

    let mut env2 = HashMap::new();
    env2.insert("q".to_owned(), q);
    let eta = intern(&mut kernel, &env2, &parse_term("λy. (y $q)").unwrap()).unwrap();
    assert_eq!(eta, q, "eta reduction must still use term_is_function");

    // PA keeps using the Φ optimization byte-for-byte.
    let mut pa = Kernel::new();
    let pa_p = intern(&mut pa, &env, &parse_term("λn. ((0 n +) n =)").unwrap()).unwrap();
    assert_eq!(pa.rpn(pa_p), "(= (0 +) I Φ)");
}

#[test]
fn set_quantifiers_reject_disabled_nat_predicates() {
    for source in [
        "theory zf\nbad = ax_forall_inst(natp, a)\n",
        "theory zf\nbad = ax_ex_intro(natp, a)\n",
        "theory zfc\nbad = ax_ex_intro(natp, a)\n",
    ] {
        let script = parse_script(source).unwrap();
        let err = execute(&script, &mut Kernel::with_theory(script.theory)).unwrap_err();
        assert_eq!(err.step.as_deref(), Some("bad"), "{source}: {err}");
        assert!(err.message.contains("natp"), "{source}: {err}");
        assert!(
            err.message.contains("not available in theory"),
            "{source}: {err}"
        );
    }
}

#[test]
fn same_named_private_parameters_do_not_conflict_across_set_imports() {
    let dir = temp_dir("private-set-params");
    fs::write(
        dir.join("prop_param.zp"),
        "theory zf\nh = assume(x)\nid = deduct(@h, x)\n",
    )
    .unwrap();
    fs::write(
        dir.join("set_param.zp"),
        "theory zf\nh = assume((x a ∈))\nid = deduct(@h, (x a ∈))\n",
    )
    .unwrap();
    let client =
        parse_script("theory zf\nimport prop = \"prop_param.zp\"\nimport set = \"set_param.zp\"\n")
            .unwrap();
    let mut session = Session::with_theory(Theory::Zf);
    let execution = session
        .check(&client, &dir)
        .expect("same-named private parameters must stay isolated");
    assert!(execution.conclusion.is_closed());
}
