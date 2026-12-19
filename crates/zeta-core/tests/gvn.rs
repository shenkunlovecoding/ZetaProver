//! GVN is a cache, not a rule.
//!
//! These tests pin the two things that can go wrong with value numbering in a
//! kernel: it must return exactly the theorem that would have been recomputed,
//! and the memo tables must not survive state that was rolled back.

use zeta_core::Kernel;

#[test]
fn repeated_checks_preserve_constraints_and_diagnostics() {
    fn errors(gvn: bool) -> Vec<String> {
        let mut k = Kernel::new();
        if gvn {
            k.enable_gvn();
        }
        let x = k.atom("x");
        let y = k.atom("y");
        for _ in 0..3 {
            k.ax_eq_refl(x).unwrap();
        }
        k.ax_le_refl(x).unwrap();
        k.ax_eq_refl(x).unwrap();
        let yy = k.app(y, &[y]);
        let errors = vec![
            k.assume(x).unwrap_err().to_string(),
            k.assume(yy).unwrap_err().to_string(),
            k.assume(k.consts().comb_i).unwrap_err().to_string(),
        ];
        k.assume(y).unwrap();
        k.assume(y).unwrap();
        assert!(k.ax_le_refl(y).is_err());
        errors
    }
    assert_eq!(errors(false), errors(true));
}

/// Builds a short derivation chain and returns the RPN of every step.
fn derivation_chain(gvn: bool) -> Vec<String> {
    let mut k = Kernel::new();
    if gvn {
        k.enable_gvn();
    }
    let c = k.consts();
    let zero = c.zero;
    let g = k.app(c.comb_c, &[c.plus, zero]);
    let a = k.app(c.comb_phi, &[c.eq, g, c.comb_i]);
    let p = k.app(c.comb_phi, &[c.imp, c.natp, a]);

    let plus0 = k.ax_plus_0().unwrap();
    let inst = k.ax_forall_inst(p, zero).unwrap();
    let step1 = k.mp(&plus0, &inst).unwrap();
    let phi_unfold = k.ax_phi(c.imp, c.natp, a, zero).unwrap();
    let step2 = k.rewrite(&phi_unfold, &step1).unwrap();
    let a_unfold = k.ax_phi(c.eq, g, c.comb_i, zero).unwrap();
    let step3 = k.rewrite(&a_unfold, &step2).unwrap();
    let sym = k.ax_eq_sym(c.zero, zero).unwrap();
    let trans = k.ax_eq_trans(zero, zero, zero).unwrap();
    vec![
        k.rpn(step1.prop()),
        k.rpn(step2.prop()),
        k.rpn(step3.prop()),
        k.rpn(sym.prop()),
        k.rpn(trans.prop()),
    ]
}

#[test]
fn gvn_recomputes_nothing_that_it_already_has() {
    let plain = derivation_chain(false);
    let numbered = derivation_chain(true);
    assert_eq!(plain, numbered, "GVN must not change any value");
}

#[test]
fn value_hits_still_consult_the_live_sort_gate() {
    let mut k = Kernel::new();
    k.enable_gvn();
    let a = k.atom("a");
    let p = k.app(k.consts().natp, &[a]);
    k.assume(p).unwrap();
    let before = k.gvn_stats().unwrap();
    k.assume(p).unwrap();
    let after = k.gvn_stats().unwrap();
    assert_eq!(after.hits, before.hits + 1);
    assert_eq!(after.gate_hits, before.gate_hits + 1);
    assert!(k.assume(a).is_err());
}

#[test]
fn gvn_reports_reused_derivations() {
    let mut k = Kernel::new();
    k.enable_gvn();
    let first = k.ax_plus_0().unwrap();
    let second = k.ax_plus_0().unwrap();
    assert_eq!(first, second, "the same rule application is the same value");

    let stats = k.gvn_stats().expect("GVN was enabled");
    assert_eq!(stats.lookups, 2);
    assert_eq!(stats.hits, 1);
    assert!(stats.hit_rate() > 0.0);
}

#[test]
fn gvn_off_means_no_stats() {
    let k = Kernel::new();
    assert!(k.gvn_stats().is_none());
}

#[test]
fn gvn_still_rejects_ill_sorted_steps() {
    let mut k = Kernel::new();
    k.enable_gvn();
    let c = k.consts();
    let a = k.atom("a");
    // `succ a` is a Nat, so it is not a proposition.
    let succ_a = k.app(c.succ, &[a]);
    assert!(k.ensure_prop(succ_a).is_err());
    // The rejected check must not have pinned `a`, GVN or not.
    assert!(k.assume(a).is_ok());
}

#[test]
fn a_rolled_back_probe_does_not_leak_a_cached_sort() {
    let mut k = Kernel::new();
    k.enable_gvn();
    let c = k.consts();
    let a = k.atom("a");
    let natp_a = k.app(c.natp, &[a]);
    // The probes bind `a : Nat` on the way and then roll the sort state back.
    // `term_is_nat_predicate_body` even infers `a` *after* binding it, which
    // caches `infer(a) = Nat` -- the entry has to be dropped with the rollback,
    // because a stale `Nat` would make the assumption below fail.
    assert!(!k.term_is_function(natp_a));
    assert!(k.term_is_nat_predicate_body(natp_a, a));
    assert!(
        k.assume(a).is_ok(),
        "a probe must not leave a sort-cache entry behind"
    );
}

#[test]
fn a_frame_resets_the_values_but_keeps_the_totals() {
    let mut k = Kernel::new();
    k.enable_gvn();
    let first = k.ax_plus_0().unwrap();
    let second = k.ax_plus_0().unwrap();
    assert_eq!(first, second);
    assert_eq!(k.gvn_stats().unwrap().hits, 1);

    // A script boundary empties the tables: values must not cross it, because
    // elaboration depends on the sort state a script establishes.
    let frame = k.begin_frame();
    k.end_frame(frame);
    let third = k.ax_plus_0().unwrap();
    assert_eq!(
        third, first,
        "the same rule application is still the same value"
    );

    let stats = k.gvn_stats().unwrap();
    assert_eq!(stats.lookups, 3, "counters accumulate across frames");
    assert_eq!(stats.hits, 1, "the new frame started with empty tables");
}

#[test]
fn frame_restores_existing_variables_bound_to_fresh_function_sorts() {
    for gvn in [false, true] {
        let mut k = Kernel::new();
        if gvn {
            k.enable_gvn();
        }
        let y = k.atom("y");
        k.ax_eq_refl(y).unwrap();
        let frame = k.begin_frame();
        let applied = k.app(y, &[k.consts().zero]);
        k.assume(applied).unwrap();
        assert!(k.term_is_function(y));
        k.end_frame(frame);

        // The arrow bound to y mentioned a variable allocated inside the frame.
        k.assume(y).unwrap();
        assert!(k.assume(applied).is_err());
    }
}

#[test]
fn nested_frames_restore_each_level_of_parameter_constraints() {
    for gvn in [false, true] {
        let mut k = Kernel::new();
        if gvn {
            k.enable_gvn();
        }
        let x = k.atom("x");
        let y = k.atom("y");
        k.ax_eq_refl(x).unwrap();
        let outer = k.begin_frame();
        k.assume(x).unwrap();
        k.ax_eq_refl(y).unwrap();
        let inner = k.begin_frame();
        k.ax_le_refl(y).unwrap();
        assert!(k.assume(y).is_err());
        k.end_frame(inner);

        assert!(k.ax_le_refl(x).is_err());
        k.assume(y).unwrap();
        k.end_frame(outer);

        k.ax_le_refl(x).unwrap();
        k.ax_le_refl(y).unwrap();
        assert!(k.assume(x).is_err());
    }
}
