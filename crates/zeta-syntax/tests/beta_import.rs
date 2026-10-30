use std::path::Path;
use zeta_core::Kernel;
use zeta_syntax::{execute_with_base, parse_script};

#[test]
fn beta_import_produces_distinct_evidence_and_transports() {
    let source = r#"
term Q = λx. (x (0 I) =)
term Q2 = ((= 0 C) I)
import a = "../../library/logic/not_exists_forall_not.zp" (P := beta($Q))
import b = "../../library/logic/not_exists_forall_not.zp" (P := beta($Q2))
sym = ax_eq_sym($Q, (= 0 C))
back = mp(@a::__beta_P, @sym)
first = rewrite_at(@back, @a, (0 0 0))
result = rewrite_at(@back, @first, (1 0 0 1))
check ((($Q ∃) False →) (((→ $Q B) False C) ∀) →)
"#;
    let mut k = Kernel::new();
    let result = execute_with_base(
        &parse_script(source).unwrap(),
        &mut k,
        Path::new("../../examples/library"),
    )
    .unwrap();
    assert!(result.conclusion.is_closed());
    assert_eq!(
        k.rpn(result.conclusion.prop()),
        "((((= (0 I) C) ∃) False →) (((→ (= (0 I) C) B) False C) ∀) →)"
    );
    let dag = result
        .proof_dag
        .as_ref()
        .expect("beta imports have real provenance");
    for name in ["a::__beta_P", "b::__beta_P"] {
        let node = &dag.nodes[dag.exports[name]];
        assert_eq!(node.rule, "rewrite_at");
        assert_eq!(node.parents.len(), 2);
        assert_eq!(dag.nodes[node.parents[0]].rule, "ax_I");
        assert_eq!(dag.nodes[node.parents[1]].rule, "ax_eq_refl");
        assert!(node.closed);
    }
    assert_ne!(dag.exports["a::__beta_P"], dag.exports["b::__beta_P"]);
    assert!(result
        .steps
        .iter()
        .any(|s| s.name.starts_with("a::__beta_P")));
    assert!(result
        .steps
        .iter()
        .any(|s| s.name.starts_with("b::__beta_P")));
    assert!(result
        .steps
        .iter()
        .any(|s| s.rule.starts_with("import/cached/")));
    assert!(result
        .steps
        .iter()
        .filter(|s| s.name.contains("::__beta_P"))
        .all(|s| s.hypotheses.is_empty()));
}

#[test]
fn beta_import_does_not_bypass_classical_gate_or_sorts() {
    let base = Path::new("../../examples/library");
    let source = "import x = \"../../library/logic/classical_guarded_not_forall_iff.zp\" (P := beta((natp I)))\n";
    let mut k = Kernel::new();
    let err = execute_with_base(&parse_script(source).unwrap(), &mut k, base).unwrap_err();
    assert!(err.message.contains("depends on classical axioms"));
    let source = "import x = \"../../library/logic/not_exists_forall_not.zp\" (P := beta((0 0)))\n";
    let mut k = Kernel::new();
    assert!(execute_with_base(&parse_script(source).unwrap(), &mut k, base).is_err());
}

#[test]
fn beta_import_private_sorts_and_evidence_collision() {
    let dir = std::env::temp_dir().join(format!("zeta-beta-sorts-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("nat.zp"),
        "a = ax_eq_refl(P)\nb = ax_natp_plus(x, 0)\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("prop.zp"),
        "a = ax_eq_refl(P)\nb = ax_imp_1(x, x)\n",
    )
    .unwrap();
    std::fs::write(dir.join("collision.zp"), "__beta_P = ax_eq_refl(P)\n").unwrap();
    let source =
        "import a = \"nat.zp\" (P := beta((0 I)))\nimport b = \"prop.zp\" (P := beta((0 I)))\n";
    let mut k = Kernel::new();
    let run = execute_with_base(&parse_script(source).unwrap(), &mut k, &dir).unwrap();
    let dag = run.proof_dag.unwrap();
    assert_ne!(dag.exports["a::__beta_P"], dag.exports["b::__beta_P"]);
    let source = "import a = \"collision.zp\" (P := beta((0 I)))\n";
    let mut k = Kernel::new();
    let err = execute_with_base(&parse_script(source).unwrap(), &mut k, &dir).unwrap_err();
    assert!(err.message.contains("conflicts with imported theorem"));
}

#[test]
fn beta_evidence_nested_import_preserves_real_dag_edges() {
    let dir = std::env::temp_dir().join(format!("zeta-beta-nested-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("inner.zp"), "result = ax_eq_refl(P)\n").unwrap();
    std::fs::write(dir.join("middle.zp"), "import child = \"inner.zp\" (P := beta((0 I)))\nsym = ax_eq_sym((0 I), 0)\nrev = mp(@child::__beta_P, @sym)\n").unwrap();
    let mut k = Kernel::new();
    let run = execute_with_base(
        &parse_script("import outer = \"middle.zp\"\n").unwrap(),
        &mut k,
        &dir,
    )
    .unwrap();
    let dag = run.proof_dag.expect("nested evidence DAG");
    let evidence = dag.exports["outer::child::__beta_P"];
    let node = &dag.nodes[evidence];
    assert_eq!(node.rule, "rewrite_at");
    assert_eq!(dag.nodes[node.parents[0]].rule, "ax_I");
    assert_eq!(dag.nodes[node.parents[1]].rule, "ax_eq_refl");
    let root = &dag.nodes[dag.root];
    assert_eq!(root.rule, "mp");
    assert_eq!(root.parents[0], evidence);
    assert_eq!(dag.nodes[root.parents[1]].rule, "ax_eq_sym");
}
