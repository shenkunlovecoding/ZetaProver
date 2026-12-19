use std::fs;
use std::path::{Path, PathBuf};

use zeta_core::Kernel;
use zeta_syntax::{execute_with_base, inline_with_base, parse_script};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../")
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("zeta-inline-{}-{name}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn execute(source: &str, base: &Path) -> (usize, Vec<String>, String) {
    let script = parse_script(source).unwrap();
    let mut kernel = Kernel::with_theory(script.theory);
    let execution = execute_with_base(&script, &mut kernel, base).unwrap();
    let rpn = kernel.rpn(execution.conclusion.prop());
    (execution.steps.len(), execution.used_axioms, rpn)
}

fn assert_round_trip(rel: &str) {
    let source_path = repo_root().join(rel);
    let source = fs::read_to_string(&source_path).unwrap();
    let base = source_path.parent().unwrap();
    let original = execute(&source, base);
    let inlined = inline_with_base(&source, base).unwrap();
    let parsed = parse_script(&inlined).unwrap();
    assert!(
        parsed.imports.is_empty(),
        "inlined script still has imports"
    );
    assert!(!inlined
        .lines()
        .any(|line| line.trim_start().starts_with("import ")));
    let round_trip = execute(&inlined, Path::new("."));
    assert_eq!(original, round_trip, "{rel}: inlined proof differs");
}

#[test]
fn inlines_beta_imports_and_evidence() {
    assert_round_trip("examples/library/beta_import_lambda_transport.zp");
}

#[test]
fn inlines_recursive_set_imports() {
    assert_round_trip("examples/set/empty_chain_client.zp");
}

#[test]
fn inlines_lambda_valued_parameter_bindings() {
    assert_round_trip("examples/library/double_induction_lambda_client.zp");
}

#[test]
fn shared_unbound_parameters_keep_one_identity() {
    let dir = scratch("shared-atoms");
    fs::write(
        dir.join("atom.zp"),
        "theory zf\nlem = ax_eq_refl((x x ∈))\n",
    )
    .unwrap();
    let root =
        "theory zf\nimport a = \"atom.zp\"\nimport b = \"atom.zp\"\ncombined = rewrite(@a, @b)\n";
    let original = execute(root, &dir);
    let inlined = inline_with_base(root, &dir).unwrap();
    assert!(parse_script(&inlined).unwrap().imports.is_empty());
    let round_trip = execute(&inlined, Path::new("."));
    assert_eq!(original.0, round_trip.0);
    assert_eq!(original.1, round_trip.1);
    assert!(round_trip.2.contains("__zp_inl_"));
}

#[test]
fn substitution_does_not_capture_lambda_variables() {
    let dir = scratch("capture");
    fs::write(
        dir.join("cap.zp"),
        "theory zf\nterm F = λx. ((x P) (x x ∈) =)\nterm G = ($F a)\nlem = ax_eq_refl($G)\n",
    )
    .unwrap();
    let root = "theory zf\nimport cap = \"cap.zp\" (P := x)\n";
    let original = execute(root, &dir);
    let inlined = inline_with_base(root, &dir).unwrap();
    let round_trip = execute(&inlined, Path::new("."));
    assert_eq!(original.0, round_trip.0);
    assert_eq!(original.1, round_trip.1);
    // The free `x` from the binding must survive; a naive textual substitution
    // would have captured it under the imported lambda binder `x`.
    assert!(original.2.contains("(x I B)"), "{}", original.2);
    assert!(round_trip.2.contains("(x I B)"), "{}", round_trip.2);
}

#[test]
fn rejects_unused_import_parameter() {
    let dir = scratch("unused-binding");
    fs::write(dir.join("leaf.zp"), "theory zf\nlem = ax_eq_refl(0)\n").unwrap();
    let root = "theory zf\nimport leaf = \"leaf.zp\" (P := z)\n";
    let err = inline_with_base(root, &dir).unwrap_err();
    assert!(err.message.contains("not a free parameter"), "{err}");
}
