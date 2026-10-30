use zeta_core::Kernel;
use zeta_syntax::{execute, parse_script};

#[test]
fn primitive_dag_distinguishes_equal_conclusions_and_ignores_dead_axioms() {
    let script = parse_script("dead = ax_mul_0(0)\na = ax_eq_refl(0)\nh = assume((0 0 =))\nidentity = deduct(@h, (0 0 =))\nchosen = mp(@a, @identity)\n").unwrap();
    let mut kernel = Kernel::new();
    let execution = execute(&script, &mut kernel).unwrap();
    let dag = execution.proof_dag.unwrap();
    assert_eq!(dag.root, 4);
    assert_eq!(dag.nodes[4].parents, vec![1, 3]);
    assert_eq!(dag.nodes[3].parents, vec![2]);
    assert_eq!(execution.steps[1].prop, execution.steps[4].prop);
    let mut todo = vec![dag.root];
    let mut visited = std::collections::HashSet::new();
    while let Some(id) = todo.pop() {
        if visited.insert(id) {
            todo.extend(&dag.nodes[id].parents);
        }
    }
    assert!(!visited.contains(&0));
    assert_eq!(visited.len(), 4);
    assert!(!dag.nodes[2].closed);
    assert!(dag.nodes[3].closed);
}

#[test]
fn imports_cache_and_substitutions_have_exact_export_edges() {
    use std::fs;
    use zeta_syntax::execute_with_base;
    let dir = std::env::temp_dir().join(format!("zeta-dag-import-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    fs::write(
        dir.join("leaf.zp"),
        "dead = ax_mul_0(0)\nvalue = ax_eq_refl(x)\n",
    )
    .unwrap();
    fs::write(dir.join("left.zp"), "import leaf = \"leaf.zp\" (x := 0)\n").unwrap();
    fs::write(dir.join("right.zp"), "import leaf = \"leaf.zp\" (x := 0)\n").unwrap();
    let source = "import left = \"left.zp\"\nimport right = \"right.zp\"\nimport other = \"leaf.zp\" (x := (0 succ))\nchosen = congr_fun(@right::leaf::value, succ)\n";
    let script = parse_script(source).unwrap();
    let mut kernel = Kernel::new();
    let execution = execute_with_base(&script, &mut kernel, &dir).unwrap();
    assert!(execution.steps.iter().any(|s| s.rule.contains("cached")));
    let dag = execution.proof_dag.unwrap();
    let root = &dag.nodes[dag.root];
    assert_eq!(root.parents, vec![dag.exports["right::leaf::value"]]);
    assert_ne!(
        dag.exports["left::leaf::value"],
        dag.exports["right::leaf::value"]
    );
    assert_ne!(
        dag.exports["other::value"],
        dag.exports["right::leaf::value"]
    );
    let mut visited = std::collections::HashSet::new();
    let mut todo = vec![dag.root];
    while let Some(id) = todo.pop() {
        if visited.insert(id) {
            todo.extend(&dag.nodes[id].parents);
        }
    }
    assert_eq!(visited.len(), 2);
    assert!(!visited.contains(&dag.exports["right::leaf::dead"]));
    assert!(!visited.contains(&dag.exports["other::value"]));
}

#[test]
fn macro_inside_import_stays_unavailable() {
    use std::fs;
    use zeta_syntax::execute_with_base;
    let dir = std::env::temp_dir().join(format!("zeta-dag-macro-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    fs::write(
        dir.join("macro.zp"),
        "a = ax_natp_succ()\nb = instantiate_mp(@a, (→ natp (natp succ B) Φ), 0)\n",
    )
    .unwrap();
    let script = parse_script("import m = \"macro.zp\"\n").unwrap();
    let execution = execute_with_base(&script, &mut Kernel::new(), &dir).unwrap();
    let dag = execution.proof_dag.unwrap();
    let b = dag.exports["m::b"];
    assert_eq!(dag.nodes[b].parents, vec![dag.exports["m::a"], b - 1]);
    assert_eq!(dag.nodes[b - 1].rule, "ax_forall_inst");
}
#[test]
fn supported_macros_track_actual_primitive_parents() {
    let script = parse_script("a = ax_eq_refl(0)\nf = weaken(@a, (0 0 =))\ng = weaken(@a, (0 0 =))\niff = iff_intro(@f, @g)\n").unwrap();
    let execution = execute(&script, &mut Kernel::new()).unwrap();
    let dag = execution.proof_dag.unwrap();
    let f = dag.exports["f"];
    let g = dag.exports["g"];
    let iff = dag.exports["iff"];
    assert_eq!(dag.nodes[f].rule, "mp");
    assert_eq!(dag.nodes[dag.nodes[f].parents[1]].rule, "ax_imp_1");
    assert_eq!(dag.nodes[f].parents[0], dag.exports["a"]);
    assert_ne!(f, g);
    assert_eq!(dag.nodes[iff].parents[0], g);
    let mid = dag.nodes[iff].parents[1];
    assert_eq!(dag.nodes[mid].parents[0], f);
    assert_eq!(dag.nodes[dag.nodes[mid].parents[1]].rule, "ax_iff_intro");
}

#[test]
fn supported_macro_imports_and_cached_aliases_keep_parents() {
    use std::fs;
    use zeta_syntax::execute_with_base;
    let dir = std::env::temp_dir().join(format!("zeta-dag-supported-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    fs::write(
        dir.join("leaf.zp"),
        "a = ax_eq_refl(0)\nw = weaken(@a, (0 0 =))\n",
    )
    .unwrap();
    let script = parse_script("import first = \"leaf.zp\"\nimport second = \"leaf.zp\"\nresult = mp(@first::a, @second::w)\n").unwrap();
    let execution = execute_with_base(&script, &mut Kernel::new(), &dir).unwrap();
    assert!(execution.steps.iter().any(|s| s.rule.contains("cached")));
    let dag = execution.proof_dag.unwrap();
    assert_eq!(
        dag.nodes[dag.root].parents,
        vec![dag.exports["first::a"], dag.exports["second::w"]]
    );
    let w = dag.exports["second::w"];
    assert_eq!(dag.nodes[w].parents[0], dag.exports["second::a"]);
    assert_eq!(dag.nodes[dag.nodes[w].parents[1]].rule, "ax_imp_1");
}

#[test]
fn fixed_macro_templates_track_each_primitive_parent() {
    let source = "a = ax_eq_refl(0)\nh = assume((0 0 =))\nweak = weaken(@h, (0 natp))\nhz = assume((0 natp))\napplied = mp(@hz, @weak)\ndouble = deduct2(@applied, (0 natp), (0 0 =))\nid = deduct(@h, (0 0 =))\nvia = deduct_mp(@h, @id, (0 0 =))\nequation = ax_eq_refl(0)\nimp = ax_imp_1((0 0 =), (0 0 =))\nrw = rewrite_then_mp(@equation, @a, @imp)\nhf = assume(False)\nex = exfalso(@hf, (0 0 =))\nclosed_ex = deduct(@ex, False)\nbase = ax_natp_0()\nstep = assume(((→ natp (→ natp (natp succ B) Φ) Φ) ∀))\nind = nat_ind(natp, @base, @step)\nclosed_ind = deduct(@ind, ((→ natp (→ natp (natp succ B) Φ) Φ) ∀))\n";
    let execution = execute(&parse_script(source).unwrap(), &mut Kernel::new()).unwrap();
    let dag = execution.proof_dag.unwrap();
    let n = |key: &str| dag.exports[key];
    let double = n("double");
    assert_eq!(dag.nodes[double].parents, vec![double - 1]);
    assert_eq!(dag.nodes[double - 1].parents, vec![n("applied")]);
    let via = n("via");
    assert_eq!(dag.nodes[via].parents, vec![via - 1]);
    assert_eq!(dag.nodes[via - 1].parents, vec![n("h"), n("id")]);
    let rw = n("rw");
    assert_eq!(dag.nodes[rw].parents, vec![rw - 1, n("imp")]);
    assert_eq!(dag.nodes[rw - 1].parents, vec![n("equation"), n("a")]);
    let ex = n("ex");
    assert_eq!(dag.nodes[ex].parents, vec![n("hf"), ex - 1]);
    assert_eq!(dag.nodes[ex - 1].rule, "ax_false_elim");
    let ind = n("ind");
    assert_eq!(dag.nodes[ind].parents, vec![n("step"), ind - 1]);
    assert_eq!(dag.nodes[ind - 1].parents, vec![n("base"), ind - 2]);
    assert_eq!(dag.nodes[ind - 2].rule, "ax_nat_ind");
}

#[test]
fn normalize_term_eq_tracks_rewrites_and_extra_arguments() {
    let script =
        parse_script("dead = ax_mul_0(0)\nnorm = normalize_term_eq(((0 I) (succ I)))\n").unwrap();
    let execution = execute(&script, &mut Kernel::new()).unwrap();
    let dag = execution.proof_dag.unwrap();
    let mut visited = std::collections::HashSet::new();
    let mut todo = vec![dag.exports["norm"]];
    while let Some(id) = todo.pop() {
        if visited.insert(id) {
            todo.extend(&dag.nodes[id].parents);
        }
    }
    assert!(!visited.contains(&dag.exports["dead"]));
    let rewrites: Vec<_> = visited
        .iter()
        .copied()
        .filter(|id| dag.nodes[*id].rule == "rewrite_at")
        .collect();
    assert!(rewrites.len() >= 2);
    let congr = *visited
        .iter()
        .find(|id| dag.nodes[**id].rule == "congr")
        .unwrap();
    assert_eq!(dag.nodes[congr].parents.len(), 1);
    assert_eq!(dag.nodes[dag.nodes[congr].parents[0]].rule, "ax_I");
    for id in rewrites {
        assert_eq!(dag.nodes[id].parents.len(), 2);
    }
    assert!(visited.iter().any(|id| dag.nodes[*id].rule == "ax_eq_refl"));
}

#[test]
fn normalize_tracks_external_theorem_and_nested_rewrites() {
    let script = parse_script(
        "dead = ax_mul_0(0)\nsource = ax_eq_refl(((0 I) (succ I)))\nnorm = normalize(@source)\n",
    )
    .unwrap();
    let execution = execute(&script, &mut Kernel::new()).unwrap();
    let dag = execution.proof_dag.unwrap();
    let mut seen = std::collections::HashSet::new();
    let mut todo = vec![dag.root];
    while let Some(id) = todo.pop() {
        if seen.insert(id) {
            todo.extend(&dag.nodes[id].parents);
        }
    }
    assert!(seen.contains(&dag.exports["source"]));
    assert!(!seen.contains(&dag.exports["dead"]));
    assert!(
        seen.iter()
            .filter(|id| dag.nodes[**id].rule == "rewrite_at")
            .count()
            >= 2
    );
    assert!(seen.iter().any(|id| dag.nodes[*id].rule == "congr"));
    let first = seen.iter().find(|id| {
        dag.nodes[**id].rule == "rewrite_at"
            && dag.nodes[**id].parents.contains(&dag.exports["source"])
    });
    assert!(first.is_some());
}

#[test]
fn fold_fallback_tracks_external_open_hypothesis() {
    let script = parse_script(
        "h = assume((0 (natp I)))\nf = fold_pred(@h, natp, 0)\nresult = deduct(@f, (0 (natp I)))\n",
    )
    .unwrap();
    let execution = execute(&script, &mut Kernel::new()).unwrap();
    let dag = execution.proof_dag.unwrap();
    let fold = dag.exports["f"];
    assert!(!dag.nodes[fold].closed);
    let mut seen = std::collections::HashSet::new();
    let mut todo = vec![fold];
    while let Some(id) = todo.pop() {
        if seen.insert(id) {
            todo.extend(&dag.nodes[id].parents);
        }
    }
    assert!(seen.contains(&dag.exports["h"]));
    assert!(seen.iter().any(|id| dag.nodes[*id].rule == "rewrite_at"));
    assert!(dag.nodes[dag.root].closed);
}

#[test]
fn generalize_and_inst_preserve_dynamic_edges_through_cache() {
    use std::fs;
    use zeta_syntax::execute_with_base;
    let dir = std::env::temp_dir().join(format!("zeta-dag-quant-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("quant.zp"), "h = assume((0 natp))\ne = ax_eq_refl((x x +))\nw = weaken(@e, (0 natp))\nopen = mp(@h, @w)\ng = generalize(x, @open)\nclosed = deduct(@g, (0 natp))\n").unwrap();
    let source = "import a = \"quant.zp\"\nimport b = \"quant.zp\"\nh = assume((0 natp))\ng = mp(@h, @b)\ni = inst(@g, 0)\nfinal = deduct(@i, (0 natp))\n";
    let execution =
        execute_with_base(&parse_script(source).unwrap(), &mut Kernel::new(), &dir).unwrap();
    assert!(execution.steps.iter().any(|s| s.rule.contains("cached")));
    let dag = execution.proof_dag.unwrap();
    let mut seen = std::collections::HashSet::new();
    let mut todo = vec![dag.root];
    while let Some(id) = todo.pop() {
        if seen.insert(id) {
            todo.extend(&dag.nodes[id].parents);
        }
    }
    assert!(seen.contains(&dag.exports["b::open"]));
    assert!(seen.contains(&dag.exports["h"]));
    assert!(!seen.contains(&dag.exports["a::open"]));
    assert!(!dag.nodes[dag.exports["i"]].closed);
    assert!(dag.nodes[dag.root].closed);
    assert!(seen
        .iter()
        .any(|id| dag.nodes[*id].rule == "ax_forall_inst"));
    assert!(seen.iter().any(|id| dag.nodes[*id].rule == "forall_intro"));
    assert!(
        seen.iter()
            .filter(|id| dag.nodes[**id].rule == "rewrite_at")
            .count()
            >= 2
    );
}

#[test]
fn fixed_unfold_macros_have_explicit_parent_edges() {
    let source = "term P = (→ natp (= (+ 0 C) I Φ) Φ)\na = ax_plus_0()\nb = instantiate_mp(@a, $P, x)\nc = unfold_phi(@b, →, natp, (= (+ 0 C) I Φ), x)\nd = unfold_phi(@c, =, (+ 0 C), I, x)\ne = unfold_i(@d, x)\n";
    let execution = execute(&parse_script(source).unwrap(), &mut Kernel::new()).unwrap();
    let dag = execution.proof_dag.unwrap();
    for (name, input, axiom) in [
        ("c", "b", "ax_Phi"),
        ("d", "c", "ax_Phi"),
        ("e", "d", "ax_I"),
    ] {
        let node = dag.exports[name];
        assert_eq!(dag.nodes[node].rule, "rewrite");
        assert_eq!(dag.nodes[node].parents, vec![node - 1, dag.exports[input]]);
        assert_eq!(dag.nodes[node - 1].rule, axiom);
    }
}
