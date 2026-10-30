//! End-to-end CLI tests.  These invoke the real binary, so they cover argument
//! parsing, file IO, the parser, the kernel and the report format together.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn exe() -> &'static str {
    env!("CARGO_BIN_EXE_zetaprover")
}

fn example(name: &str) -> String {
    format!("{}/../../examples/{name}", env!("CARGO_MANIFEST_DIR"))
}

fn run(args: &[&str]) -> std::process::Output {
    Command::new(exe())
        .args(args)
        .output()
        .expect("failed to run zetaprover")
}

fn scratch(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/test-scratch");
    fs::create_dir_all(&dir).expect("create scratch dir");
    dir.join(format!("{}-{name}", std::process::id()))
}

#[test]
fn checks_the_zero_plus_zero_example() {
    let output = run(&["check", &example("plus_0_0.zp")]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("13 steps"), "{stdout}");
    assert!(stdout.contains("((0 + 0) = 0)"), "{stdout}");
    assert!(stdout.contains("((0 0 +) 0 =)"), "{stdout}");
}

#[test]
fn json_output_reports_success_and_steps() {
    let output = run(&["check", &example("plus_0_0.zp"), "--json"]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("\"ok\": true"), "{stdout}");
    assert!(stdout.contains("\"step_count\": 13"), "{stdout}");
    assert!(stdout.contains("\"conclusion\""), "{stdout}");
    assert!(stdout.contains("\"prop\""), "{stdout}");
}

#[test]
fn failing_proof_exits_nonzero_and_explains() {
    let path = scratch("bad.zp");
    fs::write(
        &path,
        "term zero = 0\np = ax_eq_refl($zero)\ncheck ((0 0 +) 0 =)\n",
    )
    .unwrap();

    let output = run(&["check", path.to_str().unwrap()]);
    assert_eq!(output.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("check failed"), "{stderr}");
    assert!(stderr.contains("expected"), "{stderr}");

    let output = run(&["check", path.to_str().unwrap(), "--json"]);
    assert_eq!(output.status.code(), Some(1));
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("\"ok\": false"), "{stdout}");
    assert!(stdout.contains("\"kind\": \"execute\""), "{stdout}");
    assert!(stdout.contains("\"checked_steps\": 1"), "{stdout}");

    let _ = fs::remove_file(path);
}

#[test]
fn missing_file_is_a_usage_error() {
    let output = run(&["check", "/definitely/not/a/proof.zp"]);
    assert_eq!(output.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("cannot read"), "{stderr}");
}

#[test]
fn rules_lists_the_action_space() {
    let output = run(&["rules"]);
    assert!(output.status.success());
    let stdout = String::from_utf8_lossy(&output.stdout);
    for name in [
        "mp",
        "congr",
        "rewrite",
        "rewrite_at",
        "forall_intro",
        "ex_elim",
        "congr_fun",
        "assume",
        "deduct",
        "exfalso",
        "deduct2",
        "deduct_mp",
        "instantiate_mp",
        "unfold_phi",
        "unfold_i",
        "rewrite_then_mp",
        "nat_ind",
        "iff_intro",
        "weaken",
        "unfold_pred",
        "fold_pred",
        "ax_false_elim",
        "ax_plus_0",
        "ax_natp_plus",
        "ax_plus_succ",
        "ax_mul_0",
        "ax_mul_succ",
        "ax_natp_mul",
        "ax_lem",
        "ax_succ_ne_zero",
        "ax_succ_injective",
        "ax_ex_intro",
        "ax_iff_intro",
        "ax_imp_1",
        "ax_le_refl",
        "ax_lt_le_succ",
        "ax_not_lt_zero",
        "ax_le_plus",
        "ax_le_plus_cancel",
        "ax_sub_0",
        "ax_sub_succ",
        "ax_natp_sub",
        "ax_natp_succ_inv",
        "ax_natp_plus_inv",
        "ax_or_intro_left",
        "ax_or_elim",
        "∃ :",
        "≤ :",
        "< :",
        "- :",
        "∨ :",
        "ax_S",
        "ax_Phi",
        "ax_nat_ind",
        "Sort discipline",
    ] {
        assert!(stdout.contains(name), "missing {name} in:\n{stdout}");
    }
}

#[test]
fn checks_the_universal_identity() {
    let output = run(&["check", &example("universal_identity.zp")]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("8 steps"), "{stdout}");
    assert!(stdout.contains("∀n. (natp(n) → natp(n))"), "{stdout}");
    assert!(stdout.contains("((→ natp natp Φ) ∀)"), "{stdout}");
}

#[test]
fn checks_existential_iff_and_order_examples() {
    let output = run(&["check", &example("exists_zero.zp")]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("∃n. (n = 0)"), "{stdout}");
    assert!(stdout.contains("((= 0 C) ∃)"), "{stdout}");

    let output = run(&["check", &example("exists_elim.zp"), "--json"]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("\"rule\": \"ex_elim\""), "{stdout}");

    let output = run(&["check", &example("iff_intro.zp")]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("(natp(0) = natp(I(0)))"), "{stdout}");

    let output = run(&["check", &example("order_basics.zp")]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("(x < succ(x))"), "{stdout}");

    // `≥` is surface sugar: the CLI reports the primitive `≤` proposition.
    let output = run(&["check", &example("order_sugar.zp")]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("(0 ≤ succ(0))"), "{stdout}");
}

#[test]
fn checks_the_subtraction_and_order_library() {
    let output = run(&["check", &example("left_succ_plus.zp")]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("∀n. (natp(n) → ∀m. (natp(m) → ((succ(n) + m) = succ((n + m)))))"),
        "{stdout}"
    );

    let output = run(&["check", &example("le_self_plus.zp")]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("∀n. (natp(n) → ∀m. (natp(m) → (n ≤ (n + m))))"),
        "{stdout}"
    );

    let output = run(&["check", &example("nat_cases.zp")]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("∀n. (natp(n) → ((n = 0) ∨ ∃m. (n = succ(m))))"),
        "{stdout}"
    );

    let output = run(&["check", &example("sub_add.zp"), "--json"]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("∀n. (natp(n) → ∀m. (natp(m) → ((m ≤ n) → ((m + (n - m)) = n))))"),
        "{stdout}"
    );
    assert!(stdout.contains("\"rule\": \"ax_sub_succ\""), "{stdout}");
    assert!(stdout.contains("\"rule\": \"ex_elim\""), "{stdout}");

    let output = run(&["check", &example("le_exists_add.zp")]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("∀n. (natp(n) → ∀m. (natp(m) → ((n ≤ m) = ∃k. ((n + k) = m))))"),
        "{stdout}"
    );

    let output = run(&["check", &example("sub_self.zp")]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("(n - n) = 0"), "{stdout}");

    let output = run(&["check", &example("order_more.zp")]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("(((z + x) ≤ (z + y)) → (x ≤ y))"),
        "{stdout}"
    );
}

#[test]
fn checks_the_universal_plus_zero() {
    let output = run(&["check", &example("plus_zero_universal.zp")]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("21 steps"), "{stdout}");
    assert!(stdout.contains("∀n. (natp(n) → ((n + 0) = n))"), "{stdout}");
    assert!(
        stdout.contains("((→ natp (= (+ 0 C) I Φ) Φ) ∀)"),
        "{stdout}"
    );
}

#[test]
fn checks_the_universal_zero_plus_induction() {
    let output = run(&["check", &example("zero_plus_universal.zp")]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("52 steps"), "{stdout}");
    assert!(stdout.contains("∀n. (natp(n) → ((0 + n) = n))"), "{stdout}");
    assert!(stdout.contains("((→ natp (= (0 +) I Φ) Φ) ∀)"), "{stdout}");
}

#[test]
fn checks_universal_associativity_and_compound_specialization() {
    let output = run(&["check", &example("plus_assoc_universal.zp"), "--json"]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("∀n. (natp(n) → ∀m. (natp(m) → ∀k."),
        "{stdout}"
    );
    assert!(
        stdout.contains("\"rule\": \"import/ax_nat_ind\""),
        "{stdout}"
    );
    let instance = run(&["check", &example("plus_assoc_instantiated.zp")]);
    assert!(instance.status.success(), "{instance:?}");
    let stdout = String::from_utf8_lossy(&instance.stdout);
    assert!(
        stdout.contains("((((0 + 0) + 0) + 0) = ((0 + 0) + (0 + 0)))"),
        "{stdout}"
    );
}

#[test]
fn checks_plus_assoc_induct_c() {
    let output = run(&["check", &example("plus_assoc_induct_c.zp"), "--json"]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("∀n. (natp(n) →"), "{stdout}");
    assert!(stdout.contains("\"rule\": \"ax_nat_ind\""), "{stdout}");
    assert!(stdout.contains("\"rule\": \"deduct\""), "{stdout}");
}

#[test]
fn checks_unified_plus_assoc_components_entrypoint() {
    let output = run(&["check", &example("plus_assoc_components.zp"), "--json"]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("base::closed"), "{stdout}");
    assert!(stdout.contains("succ::closed"), "{stdout}");
}

#[test]
fn checks_imported_plus_assoc_zero_composition() {
    let output = run(&["check", &example("imported_plus_assoc_zero.zp"), "--json"]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("\"rule\": \"import/mp\""), "{stdout}");
    assert!(stdout.contains("assoc0::closed"), "{stdout}");
}

#[test]
fn checks_imported_plus_assoc_succ_composition() {
    let output = run(&["check", &example("imported_plus_assoc_succ.zp"), "--json"]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("\"rule\": \"import/ax_plus_succ\""),
        "{stdout}"
    );
    assert!(stdout.contains("assocs::closed"), "{stdout}");
}

#[test]
fn checks_plus_assoc_succ_component() {
    let output = run(&["check", &example("plus_assoc_succ.zp"), "--json"]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("\"rule\": \"ax_plus_succ\""), "{stdout}");
    assert!(stdout.contains("\"rule\": \"ax_eq_trans\""), "{stdout}");
}

#[test]
fn checks_plus_assoc_zero_component() {
    let output = run(&["check", &example("plus_assoc_zero.zp"), "--json"]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("\"rule\": \"ax_eq_trans\""), "{stdout}");
}

#[test]
fn checks_compound_left_zero_rewrite_lemma() {
    let output = run(&["check", &example("compound_left_zero_congr.zp"), "--json"]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("\"rule\": \"rewrite\""), "{stdout}");
}

#[test]
fn checks_compound_plus_zero_lemma() {
    let output = run(&["check", &example("compound_plus_zero.zp"), "--json"]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("(natp(a) → (natp(b) →"), "{stdout}");
    assert!(stdout.contains("\"rule\": \"ax_natp_plus\""), "{stdout}");
}

#[test]
fn checks_imported_successor_cancellation() {
    let output = run(&["check", &example("succ_cancel_imported.zp"), "--json"]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("\"rule\": \"import/ax_succ_injective\""),
        "{stdout}"
    );
    assert!(stdout.contains("\"rule\": \"deduct\""), "{stdout}");
}

#[test]
fn checks_successor_separation_example() {
    let output = run(&["check", &example("succ_separation.zp"), "--json"]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("(((0 succ) 0 =) False →)"), "{stdout}");
    assert!(
        stdout.contains("\"rule\": \"ax_succ_injective\""),
        "{stdout}"
    );
}

#[test]
fn checks_the_library_import_example() {
    let output = run(&["check", &example("library_use.zp"), "--json"]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    // Every named step of the imported file is replayed and addressable.
    for name in ["multi::h", "multi::w", "multi::discharged"] {
        assert!(
            stdout.contains(&format!("\"name\": \"{name}\"")),
            "{stdout}"
        );
    }
    // The imported open derivation keeps its hypothesis in the JSON report.
    assert!(
        stdout.contains("\"name\": \"multi::h\", \"rule\": \"import/assume\""),
        "{stdout}"
    );
    assert!(
        stdout.contains("\"hypotheses\": [\"(0 natp)\"]"),
        "{stdout}"
    );
}

#[test]
fn checks_imported_lemma_example() {
    let output = run(&["check", &example("imported_zero.zp"), "--json"]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("(0 (0 0 +) =)"), "{stdout}");
    assert!(stdout.contains("\"rule\": \"import/mp\""), "{stdout}");
}

#[test]
fn checks_the_lambda_and_macro_version() {
    let output = run(&["check", &example("zero_plus_universal_short.zp")]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("47 steps"), "{stdout}");
    assert!(stdout.contains("∀n. (natp(n) → ((0 + n) = n))"), "{stdout}");
    assert!(stdout.contains("((→ natp (= (0 +) I Φ) Φ) ∀)"), "{stdout}");
}

#[test]
fn json_trace_marks_open_derivation_steps() {
    let output = run(&["check", &example("zero_plus_universal.zp"), "--json"]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("\"step_count\": 52"), "{stdout}");
    assert!(stdout.contains("\"rule\": \"assume\""), "{stdout}");
    assert!(stdout.contains("\"rule\": \"deduct\""), "{stdout}");
    assert!(stdout.contains("\"rule\": \"ax_plus_succ\""), "{stdout}");
    // An `assume` step carries its hypothesis; a discharged step does not.
    assert!(
        stdout.contains("\"hypotheses\": [\"(x natp)\"]"),
        "{stdout}"
    );
    assert!(stdout.contains("\"hypotheses\": []"), "{stdout}");
    assert!(
        stdout.contains("\"prop\": \"((→ natp (= (0 +) I Φ) Φ) ∀)\""),
        "{stdout}"
    );
}

#[test]
fn the_nonzero_instance_still_checks() {
    let output = run(&["check", &example("one_plus_0.zp")]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("(((0 succ) 0 +) (0 succ) =)"), "{stdout}");
}

#[test]
fn json_trace_reports_intermediate_and_final_props() {
    let output = run(&["check", &example("universal_identity.zp"), "--json"]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("\"ok\": true"), "{stdout}");
    assert!(stdout.contains("\"step_count\": 8"), "{stdout}");
    // The unfolded instance and the point-free fold are both in the trace.
    assert!(stdout.contains("((x natp) (x natp) →)"), "{stdout}");
    assert!(stdout.contains("(→ natp natp x Φ)"), "{stdout}");
    assert!(
        stdout.contains("\"prop\": \"((→ natp natp Φ) ∀)\""),
        "{stdout}"
    );
}

#[test]
fn json_trace_shows_expanded_macro_steps() {
    let output = run(&["check", &example("plus_zero_universal.zp"), "--json"]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("\"step_count\": 21"), "{stdout}");
    assert!(stdout.contains("\"rule\": \"ax_forall_inst\""), "{stdout}");
    assert!(stdout.contains("\"rule\": \"ax_Phi\""), "{stdout}");
    assert!(stdout.contains("\"rule\": \"forall_intro\""), "{stdout}");
    assert!(
        stdout.contains("\"prop\": \"((→ natp (= (+ 0 C) I Φ) Φ) ∀)\""),
        "{stdout}"
    );
}

#[test]
fn ill_sorted_instantiations_are_reported_and_exit_nonzero() {
    let path = scratch("ill-sorted.zp");
    fs::write(&path, "bad = ax_eq_refl(((0 natp) natp))\n").unwrap();

    let output = run(&["check", path.to_str().unwrap()]);
    assert_eq!(output.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("ill-sorted"), "{stderr}");

    let output = run(&["check", path.to_str().unwrap(), "--json"]);
    assert_eq!(output.status.code(), Some(1));
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("\"ok\": false"), "{stdout}");
    assert!(stdout.contains("ill-sorted"), "{stdout}");

    let _ = fs::remove_file(path);
}

#[test]
fn reads_a_script_from_stdin() {
    let script = fs::read_to_string(example("plus_0_0.zp")).unwrap();
    let mut child = Command::new(exe())
        .args(["check", "-"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("spawn");
    {
        use std::io::Write;
        child
            .stdin
            .as_mut()
            .expect("stdin")
            .write_all(script.as_bytes())
            .unwrap();
    }
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("13 steps"), "{stdout}");
}

#[test]
fn checks_negation_examples_and_json_hypotheses() {
    let output = run(&["check", &example("not_false.zp")]);
    assert!(output.status.success(), "{output:?}");
    assert!(String::from_utf8_lossy(&output.stdout).contains("¬False"));
    let output = run(&["check", &example("double_negation_intro.zp"), "--json"]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("\"step_count\": 5"), "{stdout}");
    assert!(stdout.contains("\"hypotheses\""), "{stdout}");
    assert!(stdout.contains("False"), "{stdout}");
}

#[test]
fn checks_nat_duplication_example_with_s_trace() {
    let output = run(&["check", &example("double_reflexivity.zp"), "--json"]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("∀n. ((n + n) = (n + n))"), "{stdout}");
    assert!(stdout.contains("\"rule\": \"ax_S\""), "{stdout}");
}

#[test]
fn readable_check_targets_accept_lambda_predicates() {
    let output = run(&["check", &example("point_free_helpers.zp")]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("∀"), "{stdout}");
}

#[test]
fn readable_check_targets_still_reject_a_different_predicate() {
    let path = scratch("bad_lambda_check.zp");
    fs::write(
        &path,
        "plus0 = ax_plus_0()\nat = inst(@plus0, x)\nh = assume((x natp))\n\
         eq = mp(@h, @at)\nimp = deduct(@eq, (x natp))\n\
         all = generalize(x, @imp)\ncheck (λa. ((a natp) ((a 0 +) (a succ) =) →) ∀)\n",
    )
    .unwrap();

    let output = run(&["check", path.to_str().unwrap()]);
    assert_eq!(output.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("check failed"), "{stderr}");
}

#[test]
fn rules_marks_the_classical_axiom() {
    let output = run(&["rules"]);
    assert!(output.status.success());
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("ax_lem(p)"), "{stdout}");
    assert!(
        stdout.contains("p ∨ ¬p (classical excluded middle)  [classical]"),
        "{stdout}"
    );
    assert!(stdout.contains("declares"), "{stdout}");
}

#[test]
fn rules_lists_the_point_free_helpers() {
    let output = run(&["rules"]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    for signature in [
        "inst(@forall_p, x)",
        "generalize(x, @thm)",
        "normalize(@thm)",
    ] {
        assert!(stdout.contains(signature), "missing {signature}\n{stdout}");
    }
}
