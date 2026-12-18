//! Trusted-kernel contract for Z2 separation and replacement.
//!
//! These tests exercise the fixed I/K/B/C/S templates, the top-level axiom
//! shapes, and the first-order mode checker: positive first-order formulas,
//! raw-signature checks on K-erased arguments, transactional rollback, budget
//! exhaustion, and GVN interaction.

use zeta_core::{AtomId, ErrorKind, Kernel, TermId, Theory, Thm};

// ------------------------------------------------------------------
// small untrusted term-building helpers for tests
// ------------------------------------------------------------------

fn occurs(k: &Kernel, term: TermId, atom: AtomId) -> bool {
    match k.as_app(term) {
        None => k.as_atom(term) == Some(atom),
        Some((head, args)) => head == atom || args.iter().any(|arg| occurs(k, *arg, atom)),
    }
}

/// Bracket abstraction with only I/K/B/C/S, used to build test predicates.
fn lam(k: &mut Kernel, var: TermId, body: TermId) -> TermId {
    let atom = k.as_atom(var).expect("lambda variable is atomic");
    abstract_term(k, var, atom, body)
}

fn abstract_term(k: &mut Kernel, var: TermId, atom: AtomId, body: TermId) -> TermId {
    let c = k.consts();
    if body == var {
        return c.comb_i;
    }
    if !occurs(k, body, atom) {
        return k.app(c.comb_k, &[body]);
    }
    let (head, args) = k.as_app(body).expect("occurring body is an application");
    let args = args.to_vec();
    let last = *args.last().expect("application has arguments");
    let prefix = if args.len() == 1 {
        k.atom_term(head)
    } else {
        let head_term = k.atom_term(head);
        k.app(head_term, &args[..args.len() - 1])
    };
    let prefix_has = occurs(k, prefix, atom);
    let last_has = occurs(k, last, atom);
    let c = k.consts();
    match (prefix_has, last_has) {
        (true, true) => {
            let f = abstract_term(k, var, atom, prefix);
            let g = abstract_term(k, var, atom, last);
            k.app(c.comb_s, &[f, g])
        }
        (true, false) => {
            let f = abstract_term(k, var, atom, prefix);
            k.app(c.comb_c, &[f, last])
        }
        (false, true) => {
            let g = abstract_term(k, var, atom, last);
            k.app(c.comb_b, &[prefix, g])
        }
        (false, false) => unreachable!("body occurs but neither part contains the variable"),
    }
}

fn predicate(
    k: &mut Kernel,
    hint: &str,
    build: impl FnOnce(&mut Kernel, TermId) -> TermId,
) -> TermId {
    let v = k.fresh_atom(hint);
    let body = build(k, v);
    lam(k, v, body)
}

fn relation(
    k: &mut Kernel,
    hint_x: &str,
    hint_y: &str,
    build: impl FnOnce(&mut Kernel, TermId, TermId) -> TermId,
) -> TermId {
    let x = k.fresh_atom(hint_x);
    let y = k.fresh_atom(hint_y);
    let body = build(k, x, y);
    let inner = lam(k, y, body);
    lam(k, x, inner)
}

fn forall_formula(
    k: &mut Kernel,
    hint: &str,
    build: impl FnOnce(&mut Kernel, TermId) -> TermId,
) -> TermId {
    let pred = predicate(k, hint, build);
    let c = k.consts();
    k.app(c.forall, &[pred])
}

fn exists_formula(
    k: &mut Kernel,
    hint: &str,
    build: impl FnOnce(&mut Kernel, TermId) -> TermId,
) -> TermId {
    let pred = predicate(k, hint, build);
    let c = k.consts();
    k.app(c.exists, &[pred])
}

fn mem(k: &mut Kernel, x: TermId, y: TermId) -> TermId {
    let m = k.consts().mem;
    k.app(m, &[x, y])
}

fn eq(k: &mut Kernel, x: TermId, y: TermId) -> TermId {
    let e = k.consts().eq;
    k.app(e, &[x, y])
}

fn imp(k: &mut Kernel, p: TermId, q: TermId) -> TermId {
    let i = k.consts().imp;
    k.app(i, &[p, q])
}

fn and(k: &mut Kernel, p: TermId, q: TermId) -> TermId {
    let a = k.consts().and;
    k.app(a, &[p, q])
}

fn or(k: &mut Kernel, p: TermId, q: TermId) -> TermId {
    let o = k.consts().or;
    k.app(o, &[p, q])
}

fn pin_function(k: &mut Kernel, x: TermId) {
    let arg = k.fresh_atom("arg");
    let applied = k.app(x, &[arg]);
    k.ax_eq_refl(applied).expect("pin x as a function");
    assert!(k.term_is_function(x));
}

fn prop_of(thm: &Thm) -> TermId {
    thm.prop()
}

// ------------------------------------------------------------------
// fixed templates and top-level conclusions
// ------------------------------------------------------------------

#[test]
fn separation_and_replacement_templates_have_exact_fixed_rpns() {
    for theory in [Theory::Zf, Theory::Zfc] {
        // Separation.  `p = K False` exercises K-erasure in the predicate and
        // must still appear in the conclusion verbatim, not in reduced form.
        let mut k = Kernel::with_theory(theory);
        let c = k.consts();
        let a = k.fresh_atom("a");
        let p = k.app(c.comb_k, &[c.falsity]);
        let thm = k.ax_sep(a, p).expect("ax_sep");
        assert!(thm.is_closed());
        let an = k.rpn(a);
        let pn = k.rpn(p);
        let sep_applied = format!(
            "(((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) ((B (S ((∧ B) (∈ C) B) B) B) (B I C) C) B) {an} {pn} B)"
        );
        let expected = format!("({sep_applied} ∃)");
        assert_eq!(k.rpn(prop_of(&thm)), expected, "ax_sep({an},{pn}) shape");

        // Top-level constructor is exists, whose predicate is the template
        // applied to the original a and p as its last two arguments.
        let (head, args) = k.as_app(prop_of(&thm)).expect("exists application");
        assert_eq!(head, k.as_atom(c.exists).unwrap());
        assert_eq!(args.len(), 1);
        let (pred_head, pred_args) = k.as_app(args[0]).expect("template application");
        assert_eq!(pred_head, k.as_atom(c.comb_b).unwrap());
        assert_eq!(&pred_args[pred_args.len() - 2..], &[a, p]);

        // Determinism: repeated calls hash-cons to the same proposition.
        assert_eq!(k.ax_sep(a, p).unwrap().prop(), thm.prop());

        // Replacement.  Membership is the binary relation R(x,y) = x ∈ y.
        let mut k = Kernel::with_theory(theory);
        let c = k.consts();
        let a = k.fresh_atom("a");
        let r = c.mem;
        let thm = k.ax_repl(a, r).expect("ax_repl");
        assert!(thm.is_closed());
        let an = k.rpn(a);
        let rn = k.rpn(r);
        let prem_applied = format!(
            "((∀ B) ((B (S ((→ B) (∈ C) B) B) B) ((∃ B) ((S ((S B) (((∧ B) B) ((C ((B B) (B I C) B) B) I C) B) B) B) (((∀ B) B) ((C ((B B) ((S B) (((→ B) B) ((C ((B B) (B I C) B) B) I C) B) B) B) B) (= C) C) B) S) B) C) {an} {rn} B)"
        );
        let img_applied = format!(
            "((∃ B) (((∀ B) B) ((((S ((= B) (∈ C) B) B) C) B) (((∃ B) B) ((B (B (S ((∧ B) (∈ C) B) B) B) B) (C (B I C) B) C) B) B) B) {an} {rn} B)"
        );
        let expected = format!("({prem_applied} {img_applied} →)");
        assert_eq!(k.rpn(prop_of(&thm)), expected, "ax_repl({an},{rn}) shape");

        // Top-level constructor is the implication premise -> image; both
        // sides are the fixed templates applied to the original a and r.
        let (head, args) = k.as_app(prop_of(&thm)).expect("implication application");
        assert_eq!(head, k.as_atom(c.imp).unwrap());
        assert_eq!(args.len(), 2);
        for side in args {
            let (side_head, side_args) = k.as_app(*side).expect("template application");
            assert_eq!(side_head, k.as_atom(c.comb_b).unwrap());
            assert_eq!(&side_args[side_args.len() - 2..], &[a, r]);
        }
        assert_eq!(k.ax_repl(a, r).unwrap().prop(), thm.prop());
    }
}

#[test]
fn separation_and_replacement_are_rejected_in_pa_without_pinning() {
    let mut k = Kernel::new();
    let c = k.consts();
    let a = k.fresh_atom("a");
    let p = k.fresh_atom("p");
    let r = k.fresh_atom("r");

    let err = k.ax_sep(a, p).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::IllSorted);
    assert!(err.detail().contains("ax_sep"));
    k.ensure_prop(a).expect("failed ax_sep must not pin a");
    k.ensure_prop(p).expect("failed ax_sep must not pin p");

    let err = k.ax_repl(a, r).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::IllSorted);
    assert!(err.detail().contains("ax_repl"));
    k.ensure_prop(r).expect("failed ax_repl must not pin r");
    // `a` is already pinned Prop by the probe above; the PA rejection itself
    // still runs before sort inference and fails without touching it.
    k.ensure_prop(a).expect("a keeps its pinned Prop sort");
    let _ = c;
}

// ------------------------------------------------------------------
// positive mode checks
// ------------------------------------------------------------------

#[test]
fn positive_first_order_predicates_and_relations_are_accepted() {
    for theory in [Theory::Zf, Theory::Zfc] {
        // Membership predicate with external set parameters, including a.
        let mut k = Kernel::with_theory(theory);
        let a = k.fresh_atom("a");
        let s = k.fresh_atom("s");
        let p = predicate(&mut k, "x", |k, x| mem(k, x, a));
        let thm = k.ax_sep(a, p).expect("membership predicate");
        assert!(k.rpn(thm.prop()).contains(&k.rpn(a)));

        // External set parameter appearing in the formula.
        let p = predicate(&mut k, "x", |k, x| {
            let inside = mem(k, x, s);
            let in_a = mem(k, x, a);
            and(k, inside, in_a)
        });
        let thm = k.ax_sep(a, p).expect("external set parameter");
        assert!(k.rpn(thm.prop()).contains(&k.rpn(s)));

        // Conjunction, disjunction, implication, False, and proposition /
        // set equality.
        let p = predicate(&mut k, "x", |k, x| {
            let f = k.consts().falsity;
            let m = mem(k, x, a);
            let em = mem(k, x, s);
            let disj = or(k, em, f);
            let conj = and(k, m, disj);
            let prop_eq = eq(k, m, em);
            let set_eq = eq(k, x, s);
            let both = and(k, prop_eq, set_eq);
            imp(k, conj, both)
        });
        k.ax_sep(a, p).expect("connectives and equalities");

        // Nested quantifiers over the internal variable.
        let p = predicate(&mut k, "x", |k, x| {
            let inner = forall_formula(k, "y", |k, y| {
                let hy = mem(k, y, s);
                let body = exists_formula(k, "z", |k, z| {
                    let yz = mem(k, y, z);
                    let xz = mem(k, x, z);
                    and(k, yz, xz)
                });
                imp(k, hy, body)
            });
            let in_a = mem(k, x, a);
            and(k, in_a, inner)
        });
        k.ax_sep(a, p).expect("nested quantifiers");

        // Always-true formula ignoring the variable via K.
        let formula = eq(&mut k, a, a);
        let p = k.app(k.consts().comb_k, &[formula]);
        k.ax_sep(a, p).expect("K constant predicate");

        // Replacement: direct membership relation, swapped membership, and a
        // relation with nested quantifiers.
        let r = k.consts().mem;
        let thm = k.ax_repl(a, r).expect("membership relation");
        let (head, args) = k.as_app(thm.prop()).expect("implication");
        assert_eq!(head, k.as_atom(k.consts().imp).unwrap());
        assert_eq!(args.len(), 2);

        let c = k.consts();
        let r = k.app(c.comb_c, &[c.mem]);
        k.ax_repl(a, r).expect("swapped membership relation");

        let r = relation(&mut k, "x", "y", |k, x, y| {
            let nested = exists_formula(k, "z", |k, z| {
                let yz = mem(k, y, z);
                let za = mem(k, z, a);
                and(k, yz, za)
            });
            let xy = mem(k, x, y);
            and(k, xy, nested)
        });
        k.ax_repl(a, r).expect("nested relation");

        // Set equality and proposition equality in a predicate.
        let p = predicate(&mut k, "x", |k, x| {
            let set_eq = eq(k, x, x);
            let left = mem(k, x, a);
            let right = mem(k, x, a);
            let prop_eq = eq(k, left, right);
            and(k, set_eq, prop_eq)
        });
        k.ax_sep(a, p).expect("set and proposition equality");
    }
}

#[test]
fn equality_of_quantified_formulas_is_checked_as_equivalence() {
    let mut k = Kernel::with_theory(Theory::Zf);
    let a = k.fresh_atom("a");
    let p = predicate(&mut k, "x", |k, x| {
        let left = forall_formula(k, "y", |k, y| {
            let yx = mem(k, y, x);
            let ya = mem(k, y, a);
            imp(k, yx, ya)
        });
        let right = forall_formula(k, "z", |k, z| {
            let za = mem(k, z, a);
            let zx = mem(k, z, x);
            imp(k, za, zx)
        });
        eq(k, left, right)
    });
    k.ax_sep(a, p).expect("quantified proposition equality");
}

// ------------------------------------------------------------------
// rejections: whitelist, raw signatures, erased parameters, rollback
// ------------------------------------------------------------------

#[test]
fn non_first_order_predicates_and_relations_are_rejected() {
    for theory in [Theory::Zf, Theory::Zfc] {
        let mut k = Kernel::with_theory(theory);
        let a = k.fresh_atom("a");

        // Free proposition as the predicate body.
        let q = k.fresh_atom("q");
        let p = predicate(&mut k, "x", |_k, _x| q);
        assert_eq!(k.ax_sep(a, p).unwrap_err().kind(), ErrorKind::NotFirstOrder);

        // Opaque free predicate applied to the variable.
        let q = k.fresh_atom("Q");
        let p = predicate(&mut k, "x", |k, x| k.app(q, &[x]));
        assert_eq!(k.ax_sep(a, p).unwrap_err().kind(), ErrorKind::NotFirstOrder);

        // Function equality is not a first-order formula.
        let p = predicate(&mut k, "x", |k, _x| {
            let c = k.consts();
            eq(k, c.comb_i, c.comb_i)
        });
        assert_eq!(k.ax_sep(a, p).unwrap_err().kind(), ErrorKind::NotFirstOrder);

        // Equality of residual (partially applied) functions.
        let p = predicate(&mut k, "x", |k, _x| {
            let c = k.consts();
            let partial = k.app(c.comb_k, &[c.falsity]);
            eq(k, partial, partial)
        });
        assert_eq!(k.ax_sep(a, p).unwrap_err().kind(), ErrorKind::NotFirstOrder);

        // A set term that is an application rather than an atomic parameter.
        let p = predicate(&mut k, "x", |k, x| {
            let c = k.consts();
            let applied = k.app(c.comb_i, &[x]);
            // This one head-reduces to x and is allowed; use a stuck residual
            // equality of combinator applications instead.
            eq(k, applied, x)
        });
        // `I x` reduces to `x`, so this is a legal set equality.
        k.ax_sep(a, p).expect("I x head-reduces to x");

        // Replacement relation: free relation variable, free proposition,
        // and function equality.
        let r = k.fresh_atom("R");
        assert_eq!(
            k.ax_repl(a, r).unwrap_err().kind(),
            ErrorKind::NotFirstOrder
        );

        let q = k.fresh_atom("rq");
        let r = relation(&mut k, "x", "y", |_k, _x, _y| q);
        assert_eq!(
            k.ax_repl(a, r).unwrap_err().kind(),
            ErrorKind::NotFirstOrder
        );

        let r = relation(&mut k, "x", "y", |k, _x, _y| {
            let c = k.consts();
            eq(k, c.comb_i, c.comb_i)
        });
        assert_eq!(
            k.ax_repl(a, r).unwrap_err().kind(),
            ErrorKind::NotFirstOrder
        );
    }
}

#[test]
fn raw_signature_type_checks_reject_wrong_argument_types() {
    let mut k = Kernel::with_theory(Theory::Zf);
    let a_fresh = k.fresh_atom("a");
    let p_ok = predicate(&mut k, "x", |k, x| mem(k, x, a_fresh));

    // a pinned to Prop.
    let a = k.fresh_atom("a_prop");
    k.ensure_prop(a).expect("pin a : Prop");
    assert_eq!(k.ax_sep(a, p_ok).unwrap_err().kind(), ErrorKind::IllSorted);

    // a pinned to a function sort.
    let a = k.fresh_atom("a_fun");
    pin_function(&mut k, a);
    assert_eq!(k.ax_sep(a, p_ok).unwrap_err().kind(), ErrorKind::IllSorted);

    // p has sort Set rather than Set -> Prop; rollback frees a.
    let a = k.fresh_atom("a_rb");
    assert_eq!(k.ax_sep(a, a).unwrap_err().kind(), ErrorKind::IllSorted);
    k.ensure_prop(a)
        .expect("failed check rolls back a's Set pin");

    // p pinned to Set by membership elsewhere.
    let a = k.fresh_atom("a_set");
    let p = k.fresh_atom("p_set");
    let pin = mem(&mut k, p, a);
    k.ensure_prop(pin).expect("pin p, a : Set");
    assert_eq!(k.ax_sep(a, p).unwrap_err().kind(), ErrorKind::IllSorted);

    // r has sort Set -> Prop rather than Set -> Set -> Prop.
    let a = k.fresh_atom("a_repl");
    let r = predicate(&mut k, "x", |k, x| mem(k, x, a));
    assert_eq!(k.ax_repl(a, r).unwrap_err().kind(), ErrorKind::IllSorted);

    // r is a set term itself; rollback frees a.
    let a = k.fresh_atom("a_repl2");
    assert_eq!(k.ax_repl(a, a).unwrap_err().kind(), ErrorKind::IllSorted);
    k.ensure_prop(a)
        .expect("failed check rolls back a's Set pin");

    // r pinned to Set.
    let a = k.fresh_atom("a_repl3");
    let r = k.fresh_atom("r_set");
    let pin = mem(&mut k, r, a);
    k.ensure_prop(pin).expect("pin r, a : Set");
    assert_eq!(k.ax_repl(a, r).unwrap_err().kind(), ErrorKind::IllSorted);
}

#[test]
fn k_erased_hidden_parameters_are_scanned_before_erasure() {
    let mut k = Kernel::with_theory(Theory::Zf);
    let a = k.fresh_atom("a");
    let pred_ok = predicate(&mut k, "x", |k, x| mem(k, x, a));

    // p = K pred_ok q; applying p to x reduces to pred_ok x, erasing q.
    let q = k.fresh_atom("q");
    let p = k.app(k.consts().comb_k, &[pred_ok, q]);
    assert_eq!(k.ax_sep(a, p).unwrap_err().kind(), ErrorKind::NotFirstOrder);
    // Rollback leaves q free to be used as a set parameter (and a unpinned).
    let a2 = k.fresh_atom("a2");
    let pin = mem(&mut k, q, a2);
    k.ensure_prop(pin).expect("q rollback after erased scan");
    k.ensure_prop(a).expect("a rollback after erased scan");

    // Hidden parameter pinned Prop is rejected.
    let a = k.fresh_atom("a3");
    let pred_ok = predicate(&mut k, "x", |k, x| mem(k, x, a));
    let q = k.fresh_atom("q_prop");
    k.ensure_prop(q).expect("pin q : Prop");
    let p = k.app(k.consts().comb_k, &[pred_ok, q]);
    assert_eq!(k.ax_sep(a, p).unwrap_err().kind(), ErrorKind::NotFirstOrder);
    k.ensure_prop(q).expect("q keeps its Prop sort");
    k.ensure_prop(a).expect("a rolls back");

    // Hidden parameter pinned to a function is rejected.
    let a = k.fresh_atom("a4");
    let pred_ok = predicate(&mut k, "x", |k, x| mem(k, x, a));
    let q = k.fresh_atom("q_fun");
    pin_function(&mut k, q);
    let p = k.app(k.consts().comb_k, &[pred_ok, q]);
    assert_eq!(k.ax_sep(a, p).unwrap_err().kind(), ErrorKind::NotFirstOrder);
    assert!(k.term_is_function(q));
    k.ensure_prop(a)
        .expect("a rolls back after function hidden param");

    // Hidden parameter already confirmed Set is accepted.
    let a = k.fresh_atom("a5");
    let s = k.fresh_atom("s_set");
    let q = k.fresh_atom("q_set");
    let pred_ok = predicate(&mut k, "x", |k, x| mem(k, x, s));
    let pin_q = mem(&mut k, q, s);
    k.ensure_prop(pin_q).expect("pin q, s : Set");
    let p = k.app(k.consts().comb_k, &[pred_ok, q]);
    k.ax_sep(a, p)
        .expect("erased hidden parameter is a confirmed set");

    // The erased hidden parameter may also sit inside the set argument a.
    let s2 = k.fresh_atom("s2");
    let q2 = k.fresh_atom("q2");
    let c = k.consts();
    let hidden_a = k.app(c.comb_k, &[s2, q2]);
    let p = k.app(c.comb_k, &[c.falsity]);
    assert_eq!(
        k.ax_sep(hidden_a, p).unwrap_err().kind(),
        ErrorKind::NotFirstOrder
    );
    k.ensure_prop(s2).expect("s2 rollback");
}

#[test]
fn failed_mode_checks_roll_back_validation_pins() {
    let mut k = Kernel::with_theory(Theory::Zf);
    let a = k.fresh_atom("a");
    let q = k.fresh_atom("q");
    let p = predicate(&mut k, "x", |_k, _x| q);
    assert_eq!(k.ax_sep(a, p).unwrap_err().kind(), ErrorKind::NotFirstOrder);
    k.ensure_prop(a).expect("a rolls back to unpinned");
    let a2 = k.fresh_atom("a2");
    let pin = mem(&mut k, q, a2);
    k.ensure_prop(pin).expect("q rolls back to unpinned");

    // Validation pinned the free set parameter s through membership before
    // the whitelist rejected function equality; the failure must roll it back.
    let a = k.fresh_atom("a_w");
    let s = k.fresh_atom("s_w");
    let p = predicate(&mut k, "x", |k, x| {
        let c = k.consts();
        let bad = eq(k, c.comb_i, c.comb_i);
        let xs = mem(k, x, s);
        and(k, xs, bad)
    });
    assert_eq!(k.ax_sep(a, p).unwrap_err().kind(), ErrorKind::NotFirstOrder);
    k.ensure_prop(s).expect("s rolls back from validation pin");
    k.ensure_prop(a).expect("a rolls back from validation pin");
}

#[test]
fn display_names_do_not_affect_set_terms_or_internal_variables() {
    let mut k = Kernel::with_theory(Theory::Zf);
    let a = k.fresh_atom("a");
    let free1 = k.scoped_atom("x");
    let free2 = k.scoped_atom("x");
    let bound = k.scoped_atom("x");
    assert_ne!(free1, free2);
    assert_ne!(bound, free1);
    assert_eq!(k.rpn(free1), "x");
    assert_eq!(k.rpn(free2), "x");
    assert_eq!(k.rpn(bound), "x");

    // The bound placeholder has the same display name as both free set
    // parameters; only identity may distinguish them.
    let bound_eq = eq(&mut k, bound, free1);
    let bound_mem = mem(&mut k, bound, free2);
    let body = and(&mut k, bound_eq, bound_mem);
    let p = lam(&mut k, bound, body);
    k.ax_sep(a, p).expect("same-display set parameters");

    // A quantifier binder placeholder with the same display name as a free
    // set parameter: the binder is abstracted away, and the remaining free
    // atom keeps its identity.
    let a2 = k.fresh_atom("a2");
    let outer = k.scoped_atom("v");
    let inner_bound = k.scoped_atom("y");
    let free_y_1 = k.scoped_atom("y");
    let free_y_2 = k.scoped_atom("y");
    assert_ne!(free_y_1, free_y_2);
    let outer_in_inner = mem(&mut k, outer, inner_bound);
    let inner_in_free = mem(&mut k, inner_bound, free_y_1);
    let inner_body = and(&mut k, outer_in_inner, inner_in_free);
    let inner_pred = lam(&mut k, inner_bound, inner_body);
    let c = k.consts();
    let inner_formula = k.app(c.forall, &[inner_pred]);
    let outer_in_free = mem(&mut k, outer, free_y_2);
    let outer_body = and(&mut k, outer_in_free, inner_formula);
    let p = lam(&mut k, outer, outer_body);
    k.ax_sep(a2, p).expect("same-display quantifier binder");
}

#[test]
fn mode_budget_exhaustion_is_reported_and_rolled_back() {
    let mut k = Kernel::with_theory(Theory::Zf);
    let a = k.fresh_atom("a");
    let c = k.consts();
    let mut deep = eq(&mut k, a, a);
    for _ in 0..14 {
        deep = k.app(c.and, &[deep, deep]);
    }
    let p = k.app(c.comb_k, &[deep]);
    let err = k.ax_sep(a, p).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ModeBudgetExceeded);
    k.ensure_prop(a)
        .expect("budget failure must roll back the validation pin on a");
}

#[test]
fn gvn_still_runs_full_mode_validation_and_never_returns_failed_values() {
    let mut k = Kernel::with_theory(Theory::Zf);
    k.enable_gvn();
    let a = k.fresh_atom("a");
    let q = k.fresh_atom("q");
    let bad = predicate(&mut k, "x", |_k, _x| q);
    assert_eq!(
        k.ax_sep(a, bad).unwrap_err().kind(),
        ErrorKind::NotFirstOrder
    );
    assert_eq!(
        k.ax_sep(a, bad).unwrap_err().kind(),
        ErrorKind::NotFirstOrder
    );
    k.ensure_prop(a).expect("failed GVN call rolled back a");

    // A valid call is still accepted and cached, while a subsequent invalid
    // call with a different predicate is still rejected before any lookup.
    let a_set = k.fresh_atom("a_set");
    let good = predicate(&mut k, "x", |k, x| mem(k, x, a_set));
    let first = k.ax_sep(a_set, good).expect("valid GVN call");
    let second = k.ax_sep(a_set, good).expect("valid repeated GVN call");
    assert_eq!(first, second);
    let stats = k.gvn_stats().expect("GVN enabled");
    assert!(
        stats.hits >= 1,
        "repeated valid call hits GVN after validation"
    );

    let q2 = k.fresh_atom("q2");
    let bad2 = predicate(&mut k, "x", |_k, _x| q2);
    assert_eq!(
        k.ax_sep(a_set, bad2).unwrap_err().kind(),
        ErrorKind::NotFirstOrder
    );

    // Replacement with GVN enabled: invalid relation rejected, valid repeated
    // relation accepted as the same closed theorem.
    let r = k.consts().mem;
    let repl = k.ax_repl(a_set, r).expect("valid GVN replacement");
    assert_eq!(k.ax_repl(a_set, r).expect("repeat replacement"), repl);
    let r_bad = relation(&mut k, "x", "y", |_k, _x, _y| q2);
    assert_eq!(
        k.ax_repl(a_set, r_bad).unwrap_err().kind(),
        ErrorKind::NotFirstOrder
    );
}
