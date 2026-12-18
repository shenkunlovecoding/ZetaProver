//! Trusted-kernel contract for the Z0 theory switch (PA vs ZF/ZFC).
//!
//! These tests exercise the kernel directly, without parser, display or script
//! policy: a theory chooses the individual domain (`Nat` vs `Set`), enables or
//! disables vocabulary at the sort gate, and every quantifier rule explicitly
//! constrains its eigenparameter/witness to that domain, even for constant
//! predicates `K P` that ignore the variable.

use zeta_core::{ErrorKind, Kernel, TermId, Theory, Thm};

fn base_theorem(k: &mut Kernel) -> Thm {
    match k.theory() {
        Theory::Pa => k.ax_natp_0().expect("natp 0"),
        Theory::Zf | Theory::Zfc => {
            let a = k.fresh_atom("base");
            k.ax_eq_refl(a).expect("base = base")
        }
    }
}

/// Builds `pred = K P` and a proof of its instance `pred x`.  The proof is
/// obtained by rewriting the theorem of `P` with `P = K P x`, so it exists for
/// every parameter sort of `x`: `K P` ignores the variable.
fn constant_instance(k: &mut Kernel, p: TermId, p_thm: &Thm, x: TermId) -> (TermId, Thm) {
    let c = k.consts();
    let pred = k.app(c.comb_k, &[p]);
    let instance = k.app(pred, &[x]);
    let k_ax = k.ax_k(p, x).expect("K axiom");
    assert_eq!(k_ax.prop(), k.app(c.eq, &[instance, p]));
    let sym = k.ax_eq_sym(instance, p).expect("symmetry");
    let reversed = k.mp(&k_ax, &sym).expect("p = K p x");
    let instance_thm = k.rewrite(&reversed, p_thm).expect("rewrite p to K p x");
    assert_eq!(instance_thm.prop(), instance);
    (pred, instance_thm)
}

/// Pins `x` to a function sort by using it in function position.
fn pin_function(k: &mut Kernel, x: TermId, theory: Theory) {
    let arg = match theory {
        Theory::Pa => k.consts().zero,
        Theory::Zf | Theory::Zfc => k.fresh_atom("arg"),
    };
    let applied = k.app(x, &[arg]);
    k.ax_eq_refl(applied).expect("pin x as a function");
    assert!(k.term_is_function(x));
}

/// Asserts that `x` was committed to a non-`Prop` domain and that it is the
/// domain of `theory` (not an unrelated non-proposition sort).
fn assert_domain_pinned(k: &mut Kernel, x: TermId, theory: Theory) {
    assert_eq!(
        k.ensure_prop(x).unwrap_err().kind(),
        ErrorKind::IllSorted,
        "x must be pinned to a non-Prop domain"
    );
    match theory {
        Theory::Pa => {
            let natp = k.consts().natp;
            let natp_x = k.app(natp, &[x]);
            k.ensure_prop(natp_x).expect("x must be a Nat in PA");
        }
        Theory::Zf | Theory::Zfc => {
            let mem = k.consts().mem;
            let y = k.fresh_atom("probe");
            let membership = k.app(mem, &[x, y]);
            k.ensure_prop(membership)
                .expect("x must be a Set in set theory");
        }
    }
}

/// Premises for `ex_elim` with `pred = K P`: a closed proof of `∃pred` (using a
/// fresh witness) and a closed proof of `pred x → P`.
fn ex_elim_premises(k: &mut Kernel, p: TermId, p_thm: &Thm, x: TermId) -> (TermId, Thm, Thm) {
    let c = k.consts();
    let pred = k.app(c.comb_k, &[p]);
    let witness = k.fresh_atom("witness");
    let (_, witness_instance) = constant_instance(k, p, p_thm, witness);
    let intro = k.ax_ex_intro(pred, witness).expect("witness introduction");
    let exists_thm = k.mp(&witness_instance, &intro).expect("exists K p");
    assert!(exists_thm.is_closed());

    let instance = k.app(pred, &[x]);
    let hyp = k.assume(instance).expect("assume K p x");
    let k_ax = k.ax_k(p, x).expect("K axiom");
    let p_derived = k.rewrite(&k_ax, &hyp).expect("rewrite K p x to p");
    let body = k.deduct(&p_derived, instance).expect("deduct K p x");
    assert_eq!(body.prop(), k.app(c.imp, &[instance, p]));
    assert!(body.is_closed());
    (pred, exists_thm, body)
}

#[test]
fn theory_constructors_names_and_kernel_defaults() {
    assert_eq!(Theory::default(), Theory::Pa);
    assert_eq!(Theory::Pa.name(), "pa");
    assert_eq!(Theory::Zf.name(), "zf");
    assert_eq!(Theory::Zfc.name(), "zfc");
    assert_eq!(Theory::Pa.to_string(), "pa");
    assert_eq!(Theory::Zf.to_string(), "zf");
    assert_eq!(Theory::Zfc.to_string(), "zfc");

    assert_eq!(Kernel::new().theory(), Theory::Pa);
    assert_eq!(Kernel::default().theory(), Theory::Pa);
    assert_eq!(Kernel::with_theory(Theory::Zf).theory(), Theory::Zf);
    assert_eq!(Kernel::with_theory(Theory::Zfc).theory(), Theory::Zfc);
}

#[test]
fn membership_has_set_binary_signature_in_set_theories() {
    for theory in [Theory::Zf, Theory::Zfc] {
        let mut k = Kernel::with_theory(theory);
        let c = k.consts();
        let x = k.fresh_atom("x");
        let a = k.fresh_atom("a");
        let membership = k.app(c.mem, &[x, a]);
        k.ensure_prop(membership).expect("x ∈ a is a proposition");
        assert_eq!(k.ensure_prop(x).unwrap_err().kind(), ErrorKind::IllSorted);
        assert_eq!(k.ensure_prop(a).unwrap_err().kind(), ErrorKind::IllSorted);

        // `mem y` is a function; the probe must not pin y.
        let y = k.fresh_atom("y");
        let partial = k.app(c.mem, &[y]);
        assert!(k.term_is_function(partial));
        let membership = k.app(c.mem, &[y, a]);
        k.ensure_prop(membership)
            .expect("y is still free to be a Set");

        // A proposition cannot be a Set member.
        let bad = k.app(c.mem, &[c.falsity, a]);
        assert_eq!(k.ensure_prop(bad).unwrap_err().kind(), ErrorKind::IllSorted);
    }
}

#[test]
fn membership_is_an_ordinary_parameter_in_pa() {
    let k = Kernel::new();
    assert!(!k.is_constant_name("∈"));

    // Used as a Nat parameter.
    let mut k = Kernel::new();
    let c = k.consts();
    let natp_mem = k.app(c.natp, &[c.mem]);
    k.ensure_prop(natp_mem)
        .expect("∈ may be a Nat parameter in PA");
    assert_eq!(
        k.ensure_prop(c.mem).unwrap_err().kind(),
        ErrorKind::IllSorted
    );

    // Used as a proposition parameter.
    let mut k = Kernel::new();
    let m = k.consts().mem;
    k.assume(m).expect("∈ may be a proposition parameter in PA");

    // And it may be generalized as an ordinary eigenparameter.
    let mut k = Kernel::new();
    let base = base_theorem(&mut k);
    let p = base.prop();
    let m = k.consts().mem;
    let (pred, instance_thm) = constant_instance(&mut k, p, &base, m);
    let univ = k
        .forall_intro(pred, m, &instance_thm)
        .expect("∈ is not reserved in PA");
    assert!(univ.is_closed());
    let forall = k.consts().forall;
    let expected = k.app(forall, &[pred]);
    assert_eq!(univ.prop(), expected);
}

#[test]
fn reserved_names_are_theory_specific() {
    let pa = Kernel::new();
    for name in [
        "False", "0", "succ", "+", "*", "=", "→", "∀", "∃", "≤", "<", "-", "∨", "∧", "natp", "I",
        "K", "B", "C", "S", "Φ",
    ] {
        assert!(pa.is_constant_name(name), "{name} is a PA constant");
    }
    assert!(!pa.is_constant_name("∈"), "∈ is a PA parameter");
    for theory in [Theory::Zf, Theory::Zfc] {
        let k = Kernel::with_theory(theory);
        for name in [
            "False", "0", "succ", "+", "*", "=", "→", "∀", "∃", "≤", "<", "-", "∨", "∧", "natp",
            "I", "K", "B", "C", "S", "Φ", "∈",
        ] {
            assert!(
                k.is_constant_name(name),
                "{name} must stay reserved in theory {theory}"
            );
        }
    }
}

#[test]
fn disabled_pa_constants_are_rejected_in_set_theories_without_sort_pollution() {
    for theory in [Theory::Zf, Theory::Zfc] {
        let mut k = Kernel::with_theory(theory);
        let c = k.consts();
        let disabled = [
            ("0", c.zero),
            ("succ", c.succ),
            ("+", c.plus),
            ("*", c.mul),
            ("natp", c.natp),
            ("≤", c.le),
            ("<", c.lt),
            ("-", c.sub),
            ("Φ", c.comb_phi),
        ];
        for (name, term) in disabled {
            let err = k.ensure_prop(term).unwrap_err();
            assert_eq!(err.kind(), ErrorKind::IllSorted);
            let expected = format!("constant `{name}` is not available in theory {theory}");
            assert!(
                err.detail().contains(&expected),
                "unexpected detail: {}",
                err.detail()
            );
        }

        // A disabled constant is never treated as a free parameter, and a
        // failed check must roll back any parameter binding it started.
        let x = k.fresh_atom("x");
        let succ_x = k.app(c.succ, &[x]);
        let bad = k.app(c.eq, &[x, succ_x]);
        let err = k.ensure_prop(bad).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::IllSorted);
        assert!(err
            .detail()
            .contains("constant `succ` is not available in theory"));
        let membership = k.app(c.mem, &[x, x]);
        k.ensure_prop(membership)
            .expect("failed check must not pollute x's sort");
    }
}

#[test]
fn set_theories_reject_arithmetic_and_phi_axiom_constructors() {
    for theory in [Theory::Zf, Theory::Zfc] {
        let mut k = Kernel::with_theory(theory);
        let c = k.consts();
        let x = k.fresh_atom("x");
        let y = k.fresh_atom("y");
        let p = k.fresh_atom("p");
        let checks = [
            k.ax_natp_0(),
            k.ax_natp_plus(x, y),
            k.ax_natp_succ(),
            k.ax_plus_0(),
            k.ax_plus_succ(x, y),
            k.ax_nat_ind(p),
            k.ax_mul_0(x),
            k.ax_mul_succ(x, y),
            k.ax_natp_mul(x, y),
            k.ax_natp_sub(x, y),
            k.ax_natp_succ_inv(x),
            k.ax_natp_plus_inv(x, y),
            k.ax_sub_0(x),
            k.ax_sub_zero(x),
            k.ax_sub_succ(x, y),
            k.ax_le_refl(x),
            k.ax_le_zero(x),
            k.ax_le_succ(x),
            k.ax_le_trans(x, y, x),
            k.ax_le_antisym(x, y),
            k.ax_le_succ_congr(x, y),
            k.ax_le_succ_reflect(x, y),
            k.ax_lt_le_succ(x, y),
            k.ax_le_succ_lt(x, y),
            k.ax_not_lt_zero(x),
            k.ax_le_plus(x, y, x),
            k.ax_le_plus_cancel(x, y, x),
            k.ax_le_plus_left(x, y, x),
            k.ax_le_plus_cancel_left(x, y, x),
            k.ax_phi(c.imp, c.imp, c.imp, x),
        ];
        for result in checks {
            let err = result.expect_err("PA-only axiom must be rejected");
            assert_eq!(err.kind(), ErrorKind::IllSorted);
        }
        // None of the failed constructors may pin the shared parameters.
        let membership = k.app(c.mem, &[x, y]);
        k.ensure_prop(membership)
            .expect("failed axiom constructors must roll back");
    }
}

#[test]
fn nat_predicate_probe_is_disabled_outside_pa() {
    for theory in [Theory::Zf, Theory::Zfc] {
        let mut k = Kernel::with_theory(theory);
        let x = k.fresh_atom("x");
        let mem = k.consts().mem;
        let body = k.app(mem, &[x, x]);
        assert!(!k.term_is_nat_predicate_body(body, x));
        assert!(k.assume(x).is_ok(), "disabled probe must stay read-only");
    }
    let mut k = Kernel::new();
    let x = k.fresh_atom("x");
    let natp = k.consts().natp;
    let body = k.app(natp, &[x]);
    assert!(k.term_is_nat_predicate_body(body, x));
}

#[test]
fn forall_intro_enforces_theory_domain_for_constant_predicates() {
    for theory in [Theory::Pa, Theory::Zf, Theory::Zfc] {
        // Success commits the domain constraint on the eigenparameter.
        let mut k = Kernel::with_theory(theory);
        let base = base_theorem(&mut k);
        let p = base.prop();
        let x = k.fresh_atom("x");
        let (pred, instance_thm) = constant_instance(&mut k, p, &base, x);
        let univ = k
            .forall_intro(pred, x, &instance_thm)
            .expect("forall intro");
        assert!(univ.is_closed());
        let forall = k.consts().forall;
        let expected = k.app(forall, &[pred]);
        assert_eq!(univ.prop(), expected);
        assert_domain_pinned(&mut k, x, theory);

        // An eigenparameter pinned to Prop is rejected.
        let mut k = Kernel::with_theory(theory);
        let base = base_theorem(&mut k);
        let p = base.prop();
        let x = k.fresh_atom("x");
        k.ensure_prop(x).expect("pin x : Prop");
        let (pred, instance_thm) = constant_instance(&mut k, p, &base, x);
        let err = k.forall_intro(pred, x, &instance_thm).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::IllSorted);

        // An eigenparameter pinned to a function is rejected.
        let mut k = Kernel::with_theory(theory);
        let base = base_theorem(&mut k);
        let p = base.prop();
        let x = k.fresh_atom("x");
        pin_function(&mut k, x, theory);
        let (pred, instance_thm) = constant_instance(&mut k, p, &base, x);
        let err = k.forall_intro(pred, x, &instance_thm).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::IllSorted);
    }

    // In PA, a parameter already pinned to Nat is accepted.
    let mut k = Kernel::new();
    let base = base_theorem(&mut k);
    let p = base.prop();
    let x = k.fresh_atom("x");
    let natp = k.consts().natp;
    let natp_x = k.app(natp, &[x]);
    k.ensure_prop(natp_x).expect("pin x : Nat");
    let (pred, instance_thm) = constant_instance(&mut k, p, &base, x);
    let univ = k
        .forall_intro(pred, x, &instance_thm)
        .expect("Nat is the PA domain");
    assert!(univ.is_closed());
}

#[test]
fn ex_elim_enforces_theory_domain_for_constant_predicates() {
    for theory in [Theory::Pa, Theory::Zf, Theory::Zfc] {
        // Success commits the witness constraint.
        let mut k = Kernel::with_theory(theory);
        let base = base_theorem(&mut k);
        let p = base.prop();
        let x = k.fresh_atom("x");
        let (pred, exists_thm, body) = ex_elim_premises(&mut k, p, &base, x);
        let result = k.ex_elim(pred, x, p, &exists_thm, &body).expect("ex_elim");
        assert_eq!(result.prop(), p);
        assert!(result.is_closed());
        assert_domain_pinned(&mut k, x, theory);

        // An eigenparameter pinned to Prop is rejected.
        let mut k = Kernel::with_theory(theory);
        let base = base_theorem(&mut k);
        let p = base.prop();
        let x = k.fresh_atom("x");
        k.ensure_prop(x).expect("pin x : Prop");
        let (pred, exists_thm, body) = ex_elim_premises(&mut k, p, &base, x);
        let err = k.ex_elim(pred, x, p, &exists_thm, &body).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::IllSorted);

        // An eigenparameter pinned to a function is rejected.
        let mut k = Kernel::with_theory(theory);
        let base = base_theorem(&mut k);
        let p = base.prop();
        let x = k.fresh_atom("x");
        pin_function(&mut k, x, theory);
        let (pred, exists_thm, body) = ex_elim_premises(&mut k, p, &base, x);
        let err = k.ex_elim(pred, x, p, &exists_thm, &body).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::IllSorted);
    }
}

#[test]
fn ax_forall_inst_enforces_domain_and_rolls_back() {
    for theory in [Theory::Pa, Theory::Zf, Theory::Zfc] {
        // Success commits the witness constraint and keeps the expected shape.
        let mut k = Kernel::with_theory(theory);
        let base = base_theorem(&mut k);
        let p = base.prop();
        let pred = k.app(k.consts().comb_k, &[p]);
        let x = k.fresh_atom("x");
        let thm = k.ax_forall_inst(pred, x).expect("forall instantiation");
        assert!(thm.is_closed());
        let c = k.consts();
        let univ = k.app(c.forall, &[pred]);
        let instance = k.app(pred, &[x]);
        let expected = k.app(c.imp, &[univ, instance]);
        assert_eq!(thm.prop(), expected);
        assert_domain_pinned(&mut k, x, theory);

        // Pinned Prop / function witnesses are rejected.
        for pin in [false, true] {
            let mut k = Kernel::with_theory(theory);
            let base = base_theorem(&mut k);
            let p = base.prop();
            let pred = k.app(k.consts().comb_k, &[p]);
            let x = k.fresh_atom("x");
            if pin {
                pin_function(&mut k, x, theory);
            } else {
                k.ensure_prop(x).expect("pin x : Prop");
            }
            let err = k.ax_forall_inst(pred, x).unwrap_err();
            assert_eq!(err.kind(), ErrorKind::IllSorted);
        }

        // The domain bind happens before the proposition check; if the latter
        // fails, the former must be rolled back too.
        let mut k = Kernel::with_theory(theory);
        let x = k.fresh_atom("x");
        let bad_pred = match theory {
            Theory::Pa => k.consts().zero,
            Theory::Zf | Theory::Zfc => k.consts().falsity,
        };
        let err = k.ax_forall_inst(bad_pred, x).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::IllSorted);
        assert!(
            k.assume(x).is_ok(),
            "failed ax_forall_inst must roll back x's domain pin"
        );
    }
}

#[test]
fn ax_ex_intro_enforces_domain_and_rolls_back() {
    for theory in [Theory::Pa, Theory::Zf, Theory::Zfc] {
        // Success commits the witness constraint and keeps the expected shape.
        let mut k = Kernel::with_theory(theory);
        let base = base_theorem(&mut k);
        let p = base.prop();
        let pred = k.app(k.consts().comb_k, &[p]);
        let x = k.fresh_atom("x");
        let thm = k.ax_ex_intro(pred, x).expect("existential introduction");
        assert!(thm.is_closed());
        let c = k.consts();
        let instance = k.app(pred, &[x]);
        let exists = k.app(c.exists, &[pred]);
        let expected = k.app(c.imp, &[instance, exists]);
        assert_eq!(thm.prop(), expected);
        assert_domain_pinned(&mut k, x, theory);

        // Pinned Prop / function witnesses are rejected.
        for pin in [false, true] {
            let mut k = Kernel::with_theory(theory);
            let base = base_theorem(&mut k);
            let p = base.prop();
            let pred = k.app(k.consts().comb_k, &[p]);
            let x = k.fresh_atom("x");
            if pin {
                pin_function(&mut k, x, theory);
            } else {
                k.ensure_prop(x).expect("pin x : Prop");
            }
            let err = k.ax_ex_intro(pred, x).unwrap_err();
            assert_eq!(err.kind(), ErrorKind::IllSorted);
        }

        // The domain bind happens before the proposition check; if the latter
        // fails, the former must be rolled back too.
        let mut k = Kernel::with_theory(theory);
        let x = k.fresh_atom("x");
        let bad_pred = match theory {
            Theory::Pa => k.consts().zero,
            Theory::Zf | Theory::Zfc => k.consts().falsity,
        };
        let err = k.ax_ex_intro(bad_pred, x).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::IllSorted);
        assert!(
            k.assume(x).is_ok(),
            "failed ax_ex_intro must roll back x's domain pin"
        );
    }
}

#[test]
fn gvn_does_not_bypass_quantifier_domain_checks() {
    for theory in [Theory::Pa, Theory::Zf, Theory::Zfc] {
        // A cached closed value for the conclusion of forall_intro (the
        // quantified proposition does not mention the eigenparameter).
        let mut k = Kernel::with_theory(theory);
        k.enable_gvn();
        let base = base_theorem(&mut k);
        let p = base.prop();
        let good = k.fresh_atom("good");
        let (pred, good_inst) = constant_instance(&mut k, p, &base, good);
        let univ = k
            .forall_intro(pred, good, &good_inst)
            .expect("valid forall_intro");
        assert!(univ.is_closed());
        let bad = k.fresh_atom("bad");
        k.ensure_prop(bad).expect("pin bad : Prop");
        let (_, bad_inst) = constant_instance(&mut k, p, &base, bad);
        let err = k.forall_intro(pred, bad, &bad_inst).unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::IllSorted,
            "a cached forall_intro value must not bypass the domain check"
        );

        // A cached closed value for the conclusion of ex_elim (the conclusion
        // does not mention the witness, and `p` is already in the value table).
        let mut k = Kernel::with_theory(theory);
        k.enable_gvn();
        let base = base_theorem(&mut k);
        let p = base.prop();
        let x = k.fresh_atom("x");
        k.ensure_prop(x).expect("pin x : Prop");
        let (pred, exists_thm, body) = ex_elim_premises(&mut k, p, &base, x);
        let err = k.ex_elim(pred, x, p, &exists_thm, &body).unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::IllSorted,
            "a cached conclusion must not bypass the ex_elim domain check"
        );

        // A cached sort-gate verdict for ax_forall_inst's proposition.
        let mut k = Kernel::with_theory(theory);
        k.enable_gvn();
        let base = base_theorem(&mut k);
        let p = base.prop();
        let pred = k.app(k.consts().comb_k, &[p]);
        let x = k.fresh_atom("x");
        let c = k.consts();
        let univ = k.app(c.forall, &[pred]);
        let instance = k.app(pred, &[x]);
        let prop = k.app(c.imp, &[univ, instance]);
        k.ensure_prop(prop)
            .expect("cache the gate verdict while x is free");
        k.ensure_prop(x).expect("pin x : Prop");
        let err = k.ax_forall_inst(pred, x).unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::IllSorted,
            "a cached sort-gate verdict must not bypass ax_forall_inst"
        );

        // A cached sort-gate verdict for ax_ex_intro's proposition.
        let mut k = Kernel::with_theory(theory);
        k.enable_gvn();
        let base = base_theorem(&mut k);
        let p = base.prop();
        let pred = k.app(k.consts().comb_k, &[p]);
        let x = k.fresh_atom("x");
        let c = k.consts();
        let instance = k.app(pred, &[x]);
        let exists = k.app(c.exists, &[pred]);
        let prop = k.app(c.imp, &[instance, exists]);
        k.ensure_prop(prop)
            .expect("cache the gate verdict while x is free");
        k.ensure_prop(x).expect("pin x : Prop");
        let err = k.ax_ex_intro(pred, x).unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::IllSorted,
            "a cached sort-gate verdict must not bypass ax_ex_intro"
        );
    }
}

#[test]
fn zf_proves_every_set_equals_some_set_without_set_axioms() {
    for theory in [Theory::Zf, Theory::Zfc] {
        let mut k = Kernel::with_theory(theory);
        let c = k.consts();
        let x = k.fresh_atom("x");

        // y_pred = C eq = λy. (y = _); p = C eq x = λy. y = x.
        let c_eq = k.app(c.comb_c, &[c.eq]);
        let p = k.app(c.comb_c, &[c.eq, x]);
        let y_pred = k.app(c.comb_b, &[c.exists, c_eq]);
        let px = k.app(p, &[x]);
        let eq_xx = k.app(c.eq, &[x, x]);

        // p x holds by the C reduction and reflexivity.
        let c_ax = k.ax_c(c.eq, x, x).expect("C reduction");
        assert_eq!(c_ax.prop(), k.app(c.eq, &[px, eq_xx]));
        let refl = k.ax_eq_refl(x).expect("x = x");
        let sym = k.ax_eq_sym(px, eq_xx).expect("symmetry");
        let reversed = k.mp(&c_ax, &sym).expect("x = x = C eq x x");
        let px_thm = k.rewrite(&reversed, &refl).expect("p x");
        assert_eq!(px_thm.prop(), px);

        // Introduce ∃ with witness x, then fold into y_pred x.
        let intro = k.ax_ex_intro(p, x).expect("p x → ∃p");
        let exists_p = k.mp(&px_thm, &intro).expect("∃p");
        let exists_p_term = k.app(c.exists, &[p]);
        assert_eq!(exists_p.prop(), exists_p_term);
        let yx = k.app(y_pred, &[x]);
        let b_ax = k.ax_b(c.exists, c_eq, x).expect("B reduction");
        assert_eq!(b_ax.prop(), k.app(c.eq, &[yx, exists_p_term]));
        let sym = k.ax_eq_sym(yx, exists_p_term).expect("symmetry");
        let reversed = k.mp(&b_ax, &sym).expect("∃p = y_pred x");
        let folded = k.rewrite(&reversed, &exists_p).expect("fold B");
        assert_eq!(folded.prop(), yx);

        let univ = k.forall_intro(y_pred, x, &folded).expect("generalize x");
        assert!(univ.is_closed());
        let forall = k.consts().forall;
        let expected = k.app(forall, &[y_pred]);
        assert_eq!(univ.prop(), expected);
    }
}

#[test]
fn zf_proves_membership_existential_transfer_without_set_axioms() {
    for theory in [Theory::Zf, Theory::Zfc] {
        let mut k = Kernel::with_theory(theory);
        let c = k.consts();
        let a = k.fresh_atom("a");

        // in_a = C mem a = λx. x ∈ a; exists_in_a = ∃x. x ∈ a.
        let c_mem = k.app(c.comb_c, &[c.mem]);
        let in_a = k.app(c_mem, &[a]);
        let exists_in_a = k.app(c.exists, &[in_a]);
        let h_exists = k.assume(exists_in_a).expect("assume ∃x x∈a");

        // Explicitly eliminate the existential, then introduce it again.
        let x = k.fresh_atom("x");
        let x_in_a = k.app(in_a, &[x]);
        let h_in = k.assume(x_in_a).expect("assume x ∈ a");
        let intro = k.ax_ex_intro(in_a, x).expect("x∈a → ∃x x∈a");
        let derived = k.mp(&h_in, &intro).expect("∃x x∈a");
        let body = k.deduct(&derived, x_in_a).expect("x∈a → ∃x x∈a");
        let eliminated = k
            .ex_elim(in_a, x, exists_in_a, &h_exists, &body)
            .expect("ex_elim");
        let implication = k
            .deduct(&eliminated, exists_in_a)
            .expect("(∃x x∈a) → (∃x x∈a)");
        assert!(implication.is_closed());
        let expected = k.app(c.imp, &[exists_in_a, exists_in_a]);
        assert_eq!(implication.prop(), expected);

        // P = S (B imp A) A where A = B exists (C mem), so P a is
        // `(∃x. x∈a) → (∃x. x∈a)` after unfolding.
        let a_pred = k.app(c.comb_b, &[c.exists, c_mem]);
        let b_imp = k.app(c.comb_b, &[c.imp, a_pred]);
        let pred = k.app(c.comb_s, &[b_imp, a_pred]);
        let pa = k.app(pred, &[a]);
        let ax = k.app(a_pred, &[a]);

        // Fold both occurrences of exists_in_a into A a.
        let b_ax = k.ax_b(c.exists, c_mem, a).expect("B reduction");
        assert_eq!(b_ax.prop(), k.app(c.eq, &[ax, exists_in_a]));
        let sym = k.ax_eq_sym(ax, exists_in_a).expect("symmetry");
        let reverse = k.mp(&b_ax, &sym).expect("exists_in_a = A a");
        let step1 = k.rewrite(&reverse, &implication).expect("fold lhs");
        let step2 = k.rewrite(&reverse, &step1).expect("fold rhs");
        let imp_ax_ax = k.app(c.imp, &[ax, ax]);
        assert_eq!(step2.prop(), imp_ax_ax);

        // Fold `imp (A a) (A a)` into `B imp A a (A a)` via congr.
        let b_imp_ax = k.ax_b(c.imp, a_pred, a).expect("B imp reduction");
        let with_arg = k.congr(&b_imp_ax, ax).expect("congr on B imp");
        let t = k.app(b_imp, &[a, ax]);
        assert_eq!(with_arg.prop(), k.app(c.eq, &[t, imp_ax_ax]));
        let sym = k.ax_eq_sym(t, imp_ax_ax).expect("symmetry");
        let reverse = k.mp(&with_arg, &sym).expect("imp = t");
        let step3 = k.rewrite(&reverse, &step2).expect("fold implication");
        assert_eq!(step3.prop(), t);

        // Fold `t` into `P a` via the S reduction.
        let s_ax = k.ax_s(b_imp, a_pred, a).expect("S reduction");
        assert_eq!(s_ax.prop(), k.app(c.eq, &[pa, t]));
        let sym = k.ax_eq_sym(pa, t).expect("symmetry");
        let reverse = k.mp(&s_ax, &sym).expect("t = P a");
        let folded = k.rewrite(&reverse, &step3).expect("fold S");
        assert_eq!(folded.prop(), pa);

        let univ = k.forall_intro(pred, a, &folded).expect("generalize a");
        assert!(univ.is_closed());
        let forall = k.consts().forall;
        let expected = k.app(forall, &[pred]);
        assert_eq!(univ.prop(), expected);
    }
}

#[test]
fn excluded_middle_stays_sort_checkable_in_set_theories() {
    for theory in [Theory::Zf, Theory::Zfc] {
        let mut k = Kernel::with_theory(theory);
        let p = k.fresh_atom("p");
        let lem = k.ax_lem(p).expect("p ∨ ¬p");
        assert!(lem.is_closed());
        let c = k.consts();
        let negated = k.app(c.imp, &[p, c.falsity]);
        let expected = k.app(c.or, &[p, negated]);
        assert_eq!(lem.prop(), expected);

        let err = k.ax_lem(c.zero).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::IllSorted);
        assert!(err
            .detail()
            .contains("constant `0` is not available in theory"));
    }
}

#[test]
fn cross_kernel_and_cross_theory_theorems_are_rejected() {
    let mut pa = Kernel::new();
    let zero = pa.consts().zero;
    let pa_thm = pa.ax_eq_refl(zero).expect("0 = 0 in PA");

    let mut zf = Kernel::with_theory(Theory::Zf);
    let err = zf.rewrite(&pa_thm, &pa_thm).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ForeignTheorem);
    assert_eq!(
        zf.close(&pa_thm).unwrap_err().kind(),
        ErrorKind::ForeignTheorem
    );

    let falsity = zf.consts().falsity;
    let zf_thm = zf.ax_eq_refl(falsity).expect("False = False in ZF");
    let mut zfc = Kernel::with_theory(Theory::Zfc);
    let err = zfc.rewrite(&zf_thm, &zf_thm).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ForeignTheorem);

    let zf_again = Kernel::with_theory(Theory::Zf);
    let err = zf_again.close(&zf_thm).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ForeignTheorem);
}
