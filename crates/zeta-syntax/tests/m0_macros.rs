use std::path::Path;
use zeta_core::{Kernel, Theory};
use zeta_syntax::{execute, inline_with_base, parse_script, Execution};

fn run(source: &str) -> Execution {
    let script = parse_script(source).unwrap();
    execute(&script, &mut Kernel::with_theory(script.theory)).unwrap()
}

fn same_trace(short: &str, expanded: &str) {
    let script = parse_script(short).unwrap();
    let mut kernel = Kernel::with_theory(script.theory);
    let lhs = execute(&script, &mut kernel).unwrap();
    let rhs = execute(&parse_script(expanded).unwrap(), &mut kernel).unwrap();
    assert_eq!(lhs.steps.len(), rhs.steps.len());
    assert_eq!(lhs.used_axioms, rhs.used_axioms);
    let left = lhs.proof_dag.unwrap();
    let right = rhs.proof_dag.unwrap();
    assert_eq!(left.nodes.len(), lhs.steps.len());
    for (i, (a, b)) in lhs.steps.iter().zip(&rhs.steps).enumerate() {
        assert_eq!(
            (&a.rule, a.prop, &a.hypotheses),
            (&b.rule, b.prop, &b.hypotheses),
            "step {i}"
        );
        assert_eq!(left.nodes[i].parents, right.nodes[i].parents, "parents {i}");
    }
}

#[test]
fn compare_all_three_macros_to_primitive_only_scripts() {
    let prefix = "u = assume((natp ∀))\n";
    let end = "end = deduct(@z, (natp ∀))";
    same_trace(
        &format!("{prefix}z = specialize(@u, 0)\n{end}"),
        &format!("{prefix}ax = ax_forall_inst(natp, 0)\ni = mp(@u, @ax)\nrefl = ax_eq_refl((0 natp))\nz = rewrite(@refl, @i)\n{end}"),
    );
    let prefix = "z = ax_natp_0()\na = ax_ex_intro(natp, 0)\ne = mp(@z, @a)\n";
    let body = "i = ax_ex_intro(natp, x)\nq = mp(@h, @i)\n";
    same_trace(
        &format!("{prefix}h = witness(@e, x)\n{body}done = finish_witness(@e, x, @q)"),
        &format!("{prefix}hx = assume((x natp))\nrefl = ax_eq_refl((x natp))\nh = rewrite(@refl, @hx)\n{body}b = deduct(@q, (x natp))\ndone = ex_elim(natp, x, (natp ∃), @e, @b)"),
    );
}

#[test]
fn specialize_preserves_all_inst_and_mp_edges() {
    let base = "h = assume((x natp))\nv = generalize(y, @h)\ni = deduct(@v, (x natp))\nu = generalize(x, @i)\nz = ax_natp_0()\n";
    same_trace(
        &format!("{base}r = specialize(@u, 0, @z, 0)"),
        &format!("{base}a = inst(@u, 0)\nb = mp(@z, @a)\nr = inst(@b, 0)"),
    );
    let base =
        "h = assume((x natp))\ni = deduct(@h, (x natp))\nu = generalize(x, @i)\nz = ax_natp_0()\n";
    same_trace(
        &format!("{base}r = specialize(@u, 0, @z)"),
        &format!("{base}a = inst(@u, 0)\nr = mp(@z, @a)"),
    );
    let base = "theory zf\nh = assume((x y ∈))\ni = deduct(@h, (x y ∈))\nv = generalize(y, @i)\nu = generalize(x, @v)\np = assume((a b ∈))\n";
    same_trace(
        &format!("{base}r = specialize(@u, a, b, @p)\nc = deduct(@r, (a b ∈))"),
        &format!(
            "{base}a1 = inst(@u, a)\na2 = inst(@a1, b)\nr = mp(@p, @a2)\nc = deduct(@r, (a b ∈))"
        ),
    );
    let base = "h = assume((x natp))\nj = ax_and_intro((x natp), (x natp))\n";
    same_trace(
        &format!("{base}r = specialize(@j, @h, @h)\nc = deduct(@r, (x natp))"),
        &format!("{base}a = mp(@h, @j)\nr = mp(@h, @a)\nc = deduct(@r, (x natp))"),
    );
}

#[test]
fn witness_is_exact_not_an_extra_axiom() {
    let prefix =
        "theory zf\nterm P = λy. (y a =)\nr = ax_eq_refl(a)\ne = exists_intro($P, a, @r)\n";
    let body = "q = rewrite(@h, @h)\n";
    same_trace(&format!("{prefix}h = witness(@e, x)\n{body}done = finish_witness(@e, x, @q)"), &format!("{prefix}hx = assume((x $P))\nh = unfold_pred(@hx, $P, x)\n{body}branch = deduct(@q, (x $P))\ndone = ex_elim($P, x, (a a =), @e, @branch)"));
}

#[test]
fn reject_bad_shapes_unproved_arguments_and_escaping_witnesses() {
    for src in [
        "r = specialize(@p)",
        "r = specialize(x, y)",
        "r = witness(@e)",
        "r = finish_witness(@e, x, y)",
    ] {
        assert!(parse_script(src).is_err(), "{src}");
    }
    for (body, fragment) in [
        ("r = specialize(@e, x)", "universal"),
        ("r = specialize(@e, @missing)", "not-yet-proved"),
        ("r = specialize(@e, @e)", "mp:"),
        ("r = witness(@h, y)", "existential"),
        ("r = witness(@e, (a I))", "atomic"),
        ("r = finish_witness(@e, x, @h)", "ex_elim"),
        ("r = finish_witness(@e, y, @h)", "deduct"),
        ("r = finish_witness(@e, x, @e)", "deduct"),
    ] {
        let src = format!("theory zf\ne = ax_empty()\nh = witness(@e, x)\n{body}");
        let err = execute(
            &parse_script(&src).unwrap(),
            &mut Kernel::with_theory(Theory::Zf),
        )
        .unwrap_err();
        assert!(err.message.contains(fragment), "{body}: {err}");
    }
}

#[test]
fn unique_empty_witness_survives_inline() {
    let base = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/m0");
    let src = include_str!("../../../examples/m0/unique_witness.zp");
    let inline = inline_with_base(src, &base).unwrap();
    let result = run(&inline);
    assert!(result.proof_dag.is_some());
    assert!(!result.used_axioms.iter().any(|name| name == "ax_choice"));
}
