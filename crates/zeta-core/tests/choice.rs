//! Trusted-kernel contract for Z4 choice axiom (`ax_choice`).
//!
//! These tests pin the exact conclusion RPN in ZFC, verify the top-level
//! implication and that the original `f` is retained, check that PA and ZF
//! reject the axiom before sort inference without pinning parameters, exercise
//! transaction rollback for ill-sorted ZFC arguments (including fresh atoms
//! pinned partway through inference), and confirm determinism, hash-consing,
//! and an I/K/B/C/S-only template without Φ.

use std::collections::BTreeSet;

use zeta_core::{AtomId, ErrorKind, Kernel, TermId, Theory};

/// The exact choice conclusion RPN for a parameter displayed as `{an}`.
fn choice_conclusion(an: &str) -> String {
    format!(
        "(((∧ (∀ ((S ((→ B) (∈ C) B) B) (∃ (∈ C) B) C) B) B) (∀ ((S ((→ B) (∈ C) B) B) ((∀ B) ((B (S ((→ B) (∈ C) B) B) B) ((S ((∨ B) = B) B) ((C ((→ B) ((∃ B) ((B (S ((∧ B) (∈ C) B) B) B) (∈ C) C) B) B) B) False C) S) C) B) S) B) {an} S) (((∀ B) ((B (S ((→ B) (∈ C) B) B) B) ((∃ B) ((S ((S B) (((∧ B) B) (((S ((∧ B) (∈ C) B) B) C) (∈ C) B) B) B) B) (((∀ B) B) ((C ((B B) ((S B) (((→ B) B) (((S ((∧ B) (∈ C) B) B) C) (∈ C) B) B) B) B) B) (= C) C) B) S) B) C) {an} B) ∃) →)"
    )
}

fn collect_atom_names(k: &Kernel, term: TermId, out: &mut BTreeSet<String>) {
    if let Some(atom) = k.as_atom(term) {
        out.insert(k.atom_name(atom).to_owned());
        return;
    }
    let (head, args) = k.as_app(term).expect("term is an atom or application");
    out.insert(k.atom_name(head).to_owned());
    for arg in args {
        collect_atom_names(k, *arg, out);
    }
}

fn count_atom(k: &Kernel, term: TermId, target: AtomId) -> usize {
    if k.as_atom(term) == Some(target) {
        return 1;
    }
    match k.as_app(term) {
        Some((head, args)) => {
            let mut count = usize::from(head == target);
            for arg in args {
                count += count_atom(k, *arg, target);
            }
            count
        }
        None => 0,
    }
}

/// Asserts that every atom in the conclusion is either the original parameter,
/// one of the set-theory/logical constants, or an I/K/B/C/S combinator, and
/// that the canonical RPN never mentions Φ or a binder.
fn assert_choice_template_only(k: &Kernel, term: TermId, parameter: Option<&str>) {
    let mut atoms = BTreeSet::new();
    collect_atom_names(k, term, &mut atoms);
    for name in atoms {
        if parameter == Some(name.as_str()) {
            continue;
        }
        if matches!(
            name.as_str(),
            "∀" | "∃" | "∈" | "∧" | "∨" | "→" | "=" | "False"
        ) {
            continue;
        }
        assert!(
            matches!(name.as_str(), "I" | "K" | "B" | "C" | "S"),
            "unexpected atom `{name}` in a fixed choice template"
        );
    }
    let rpn = k.rpn(term);
    assert!(!rpn.contains('Φ'), "template must not use Φ: {rpn}");
    assert!(
        !rpn.contains('λ'),
        "template must not contain a binder: {rpn}"
    );
    for forbidden in ["natp", "succ"] {
        assert!(
            !rpn.contains(forbidden),
            "template must not mention {forbidden}: {rpn}"
        );
    }
}

#[test]
fn choice_has_exact_rpn_shape_and_preserves_f() {
    let mut k = Kernel::with_theory(Theory::Zfc);
    let c = k.consts();
    let f = k.fresh_atom("f");
    let fn_name = k.rpn(f);

    let thm = k.ax_choice(f).expect("ax_choice");
    assert!(thm.is_closed());
    assert!(k.hypotheses(&thm).expect("same kernel").is_empty());
    let prop = thm.prop();
    assert_eq!(k.rpn(prop), choice_conclusion(&fn_name));

    // Top-level implication with the premise and the existential conclusion
    // syntactically visible.
    let (head, args) = k.as_app(prop).expect("implication application");
    assert_eq!(head, k.as_atom(c.imp).unwrap());
    assert_eq!(args.len(), 2);
    let premise = args[0];
    let conclusion = args[1];

    // Prem(f) = S (... ) f; the original f is the last argument.
    let (premise_head, premise_args) = k.as_app(premise).expect("premise application");
    assert_eq!(premise_head, k.as_atom(c.comb_s).unwrap());
    assert_eq!(premise_args.len(), 3);
    assert_eq!(*premise_args.last().unwrap(), f);

    // Conclusion = ∃(Sel f), where Sel(f) is a B application ending in f.
    let (exists_head, exists_args) = k.as_app(conclusion).expect("exists application");
    assert_eq!(exists_head, k.as_atom(c.exists).unwrap());
    assert_eq!(exists_args.len(), 1);
    let (selector_head, selector_args) = k.as_app(exists_args[0]).expect("selector application");
    assert_eq!(selector_head, k.as_atom(c.comb_b).unwrap());
    assert_eq!(selector_args.len(), 3);
    assert_eq!(*selector_args.last().unwrap(), f);

    // Original f is retained twice (once in Prem and once in Sel), and no
    // other free parameter or temporary atom leaks into the conclusion.
    let f_atom = k.as_atom(f).unwrap();
    assert_eq!(count_atom(&k, prop, f_atom), 2);
    let mut atoms = BTreeSet::new();
    collect_atom_names(&k, prop, &mut atoms);
    atoms.remove(&fn_name);
    let expected: BTreeSet<String> = ["∀", "∃", "∈", "∧", "∨", "→", "=", "False", "B", "C", "S"]
        .into_iter()
        .map(String::from)
        .collect();
    assert_eq!(atoms, expected);
    assert_choice_template_only(&k, prop, Some(&fn_name));
}

#[test]
fn choice_is_deterministic_and_hash_consed() {
    let mut k = Kernel::with_theory(Theory::Zfc);
    let f = k.fresh_atom("f");
    let first = k.ax_choice(f).expect("ax_choice");
    let second = k.ax_choice(f).expect("ax_choice again");
    let third = k.ax_choice(f).expect("ax_choice third");
    assert_eq!(first.prop(), second.prop());
    assert_eq!(second.prop(), third.prop());

    // The conclusion pieces themselves are shared TermIds, not rebuilt copies.
    let (_, first_args) = k.as_app(first.prop()).expect("implication");
    let (_, second_args) = k.as_app(second.prop()).expect("implication");
    assert_eq!(first_args, second_args);
    let (_, first_sel) = k.as_app(first_args[1]).expect("exists");
    let (_, second_sel) = k.as_app(second_args[1]).expect("exists");
    assert_eq!(first_sel, second_sel);

    // A distinct fresh atom with the same display hint gets a distinct term
    // and therefore a distinct conclusion.
    let other = k.fresh_atom("f");
    assert_ne!(other, f);
    let other_thm = k.ax_choice(other).expect("ax_choice on other atom");
    assert_ne!(other_thm.prop(), first.prop());
}

#[test]
fn choice_is_rejected_in_pa_and_zf_before_sort_inference() {
    for (theory, actual) in [(Theory::Zf, "zf"), (Theory::Pa, "pa")] {
        let mut k = Kernel::with_theory(theory);
        let c = k.consts();
        let f = k.fresh_atom("f");

        let err = k.ax_choice(f).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::IllSorted);
        let detail = err.detail();
        assert!(
            detail.contains("choice axiom `ax_choice` is only available in theory zfc"),
            "unexpected detail: {detail}"
        );
        assert!(
            detail.contains(&format!("current theory: {actual}")),
            "detail must name the actual theory: {detail}"
        );
        assert!(!detail.contains("ill-sorted proposition"));

        // The guard runs before sort inference: even an ill-sorted argument
        // reports the theory rejection and pins nothing.
        let e = k.fresh_atom("e");
        let bad = k.app(c.mem, &[e, c.falsity]);
        let err = k.ax_choice(bad).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::IllSorted);
        assert!(
            err.detail()
                .contains("choice axiom `ax_choice` is only available in theory zfc"),
            "unexpected detail: {}",
            err.detail()
        );
        assert!(!err.detail().contains("ill-sorted proposition"));

        // No parameter was pinned by either rejected call.
        k.ensure_prop(f).expect("failed ax_choice must not pin f");
        k.ensure_prop(e).expect("failed ax_choice must not pin e");

        // Another untouched atom can still be pinned to its native sort.
        let h = k.fresh_atom("h");
        assert_eq!(k.ax_choice(h).unwrap_err().kind(), ErrorKind::IllSorted);
        match theory {
            Theory::Pa => {
                k.ax_le_refl(h)
                    .expect("failed PA ax_choice must leave h usable as Nat");
            }
            Theory::Zf => {
                k.ax_pair(h, h)
                    .expect("failed ZF ax_choice must leave h usable as Set");
            }
            Theory::Zfc => unreachable!(),
        }
        assert_eq!(k.theory(), theory);
    }
}

#[test]
fn choice_rejects_non_set_and_invalid_sort_f_with_rollback() {
    let mut k = Kernel::with_theory(Theory::Zfc);
    let c = k.consts();
    let formula = k.app(c.eq, &[c.falsity, c.falsity]);

    // A Prop formula and a relation constant are not Set arguments.
    assert_eq!(
        k.ax_choice(formula).unwrap_err().kind(),
        ErrorKind::IllSorted
    );
    assert_eq!(k.ax_choice(c.mem).unwrap_err().kind(), ErrorKind::IllSorted);

    // A partially inferred argument pins a fresh atom to Set before hitting
    // the mismatched component; the failed call must roll that back.
    let b = k.fresh_atom("b");
    let bad_b = k.app(c.mem, &[b, c.falsity]);
    assert_eq!(k.ax_choice(bad_b).unwrap_err().kind(), ErrorKind::IllSorted);
    k.ensure_prop(b)
        .expect("failed ax_choice must roll back b's inferred Set sort");

    // A fresh atom pinned to Prop partway through the argument must also be
    // rolled back, leaving it free to be used as a Set afterwards.
    let d = k.fresh_atom("d");
    let bad_d = k.app(c.eq, &[d, c.falsity]);
    assert_eq!(k.ax_choice(bad_d).unwrap_err().kind(), ErrorKind::IllSorted);
    k.ax_pair(d, d)
        .expect("failed ax_choice must roll back d's inferred Prop sort");

    // A failed check must not disturb an already-valid Set parameter.
    let x = k.fresh_atom("x");
    k.ax_pair(x, x).expect("valid pair pins x to Set");
    assert_eq!(
        k.ax_choice(formula).unwrap_err().kind(),
        ErrorKind::IllSorted
    );
    k.ax_union(x)
        .expect("existing valid Set parameter survives a failed ax_choice");
}
