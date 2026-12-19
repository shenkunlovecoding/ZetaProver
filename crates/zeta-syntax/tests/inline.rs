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
fn documented_definition_example_round_trips() {
    let dir = scratch("documented-definitions");
    let mut examples = include_str!("../../../docs/m0-definitions.md")
        .split("```text\n")
        .skip(1)
        .map(|block| block.split_once("```").unwrap().0);
    fs::write(dir.join("membership.zp"), examples.next().unwrap()).unwrap();
    let source = examples.next().unwrap();
    let flat = inline_with_base(source, &dir).unwrap();
    assert_eq!(execute(source, &dir), execute(&flat, Path::new(".")));
}

#[test]
fn definitions_compose_across_imports_and_bindings() {
    let dir = scratch("definitions");
    fs::write(dir.join("leaf.zp"), "theory zf\nprivate term Hidden = x\nterm Value = $Hidden\np = ax_eq_refl($Value)\ncheck ($Hidden $Hidden =)\n").unwrap();
    fs::write(dir.join("mid.zp"), "theory zf\nimport leaf = \"leaf.zp\" (x := t)\nterm Public = $leaf::Value\np = ax_eq_refl($Public)\n").unwrap();
    let source = r#"theory zf
import a = "mid.zp" (t := X)
term Value = $a::Public
term Pred = λX. (X $a::leaf::Value ∈)
private term Actual = ($Value Y ∈)
import b = "leaf.zp" (x := $Actual)
term Final = $b::Value
p = ax_eq_refl($Final)
check ((X Y ∈) (X Y ∈) =)
"#;
    let original = execute(source, &dir);
    let flat = inline_with_base(source, &dir).unwrap();
    assert!(flat.contains("private term Actual"));
    assert!(!flat.contains("::"));
    assert_eq!(original, execute(&flat, Path::new(".")));
}

#[test]
fn private_alias_cannot_be_imported_even_via_same_named_parameter() {
    let dir = scratch("private-def");
    fs::write(
        dir.join("leaf.zp"),
        "private term X = (X X =)\np = ax_eq_refl($X)\n",
    )
    .unwrap();
    for source in [
        "import a = \"leaf.zp\"\nterm Bad = $a::X\np = ax_eq_refl($Bad)",
        "import a = \"leaf.zp\"\np = ax_eq_refl($a::X)",
        "import a = \"leaf.zp\" (X := $Loop)\nterm Loop = $a::X",
    ] {
        let parsed = parse_script(source).unwrap();
        assert!(execute_with_base(&parsed, &mut Kernel::new(), &dir).is_err());
        assert!(inline_with_base(source, &dir).is_err());
    }
    assert!(parse_script("private term A = x\nterm A = y").is_err());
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

#[test]
fn rejects_invalid_conclusions_at_root_and_in_imports() {
    let dir = scratch("invalid-conclusions");
    let root = "import c = \"child.zp\"\nq = ax_eq_refl(0)\ncheck (0 0 =)\n";
    for (source, line, reason) in [
        ("p = assume(P)\n", 1, "proof is not closed"),
        ("p = ax_eq_refl(0)\ncheck False\n", 2, "check failed"),
        ("p = ax_eq_refl(0)\ncheck 0\n", 2, "check target"),
    ] {
        let err = inline_with_base(source, &dir).unwrap_err();
        assert_eq!(err.line, line);
        assert!(err.message.contains(reason), "{err}");

        fs::write(dir.join("child.zp"), source).unwrap();
        let err = inline_with_base(root, &dir).unwrap_err();
        assert_eq!(err.step.as_deref(), Some("import c"));
        assert!(err.message.contains(reason), "{err}");
    }
}

#[test]
fn checks_import_only_modules_against_their_last_import() {
    let dir = scratch("import-check");
    fs::write(dir.join("leaf.zp"), "p = ax_eq_refl(x)\n").unwrap();
    let imports = "import a = \"leaf.zp\" (x := I)\nimport b = \"leaf.zp\" (x := 0)\n";
    let root = "import c = \"child.zp\"\ncheck (0 0 =)\n";
    let child = dir.join("child.zp");
    fs::write(&child, format!("{imports}check (I I =)\n")).unwrap();
    let err = inline_with_base(root, &dir).unwrap_err();
    assert!(err.message.contains("check failed"), "{err}");

    fs::write(&child, format!("{imports}check ($b::x 0 =)\n")).unwrap();
    let inlined = inline_with_base(root, &dir).unwrap();
    assert_eq!(inlined.matches("check ").count(), 1);
    assert_eq!(execute(root, &dir), execute(&inlined, Path::new(".")));
}
