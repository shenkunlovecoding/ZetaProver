//! The sort gate is transactional: a rejected check must leave no trace, and a
//! successful one must persist.
//!
//! Binding a parameter to one sort is permanent, so the kernel journals the
//! bindings each check writes and undoes exactly those on failure.  These tests
//! pin that contract from the outside, because a journal that forgets to undo a
//! binding to a *pre-existing* variable (as opposed to a variable allocated
//! inside the failed check) would silently pin a parameter and reject a later,
//! unrelated proof.

use zeta_core::Kernel;

#[test]
fn a_successful_check_commits_its_parameter_sorts() {
    let mut k = Kernel::new();
    let c = k.consts();
    let a = k.atom("a");
    let natp_a = k.app(c.natp, &[a]);
    assert!(k.ensure_prop(natp_a).is_ok(), "`natp a` is well sorted");
    // `a` is now a Nat parameter for the rest of the kernel's life.
    assert!(
        k.ensure_prop(a).is_err(),
        "a committed `a : Nat` must stay committed"
    );
}

#[test]
fn a_rejected_check_rolls_back_bindings_to_existing_variables() {
    let mut k = Kernel::new();
    let c = k.consts();
    let a = k.atom("a");
    // `succ : Nat -> Nat`, so checking `succ a` as a proposition binds `a`'s
    // persistent sort variable to Nat *before* the final `Nat = Prop` clash.
    let succ_a = k.app(c.succ, &[a]);
    assert!(k.ensure_prop(succ_a).is_err());
    // The rejected check must have undone that binding: `a` can still be a
    // proposition, which is what `assume` asks the gate for.
    assert!(
        k.assume(a).is_ok(),
        "a failed check must not pin `a` to Nat"
    );
}

#[test]
fn read_only_probe_queries_never_pin_parameter_sorts() {
    let mut k = Kernel::new();
    let c = k.consts();
    let a = k.atom("a");
    let natp_a = k.app(c.natp, &[a]);
    // Asking whether `natp a` is a function infers `a : Nat` on the way, and
    // must throw that away.
    assert!(!k.term_is_function(natp_a));
    // `natp a` is a Nat-to-Prop body, so this query infers `a : Nat` too.
    assert!(k.term_is_nat_predicate_body(natp_a, a));
    assert!(k.assume(a).is_ok(), "a probe query must not pin `a` to Nat");
}
