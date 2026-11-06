//! A long-lived session must be indistinguishable from one process per script.
//!
//! A [`Session`] reuses one kernel and one import cache across scripts, and it
//! mints private atoms canonically per replay world so that replaying a module
//! twice produces the *same* terms.  These tests pin that property, because it
//! is what makes sharing a cached replay across scripts legitimate.

use std::path::Path;

use zeta_syntax::{parse_script, Execution, Session};

fn library() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../library/nat/induction")
}

fn check(session: &mut Session, base: &Path, source: &str) -> Execution {
    let script = parse_script(source).expect("script parses");
    session.check(&script, base).expect("script checks")
}

const BOUNDED_PREFIX_CLOSED_SPLIT: &str =
    include_str!("../../../library/nat/induction/bounded_prefix_closed_split.zp");
const STRONG_INDUCTION: &str = include_str!("../../../library/nat/induction/strong_induction.zp");

#[test]
fn a_session_checks_the_same_script_twice_to_the_same_terms() {
    let base = library();
    let mut session = Session::with_gvn();
    let first = check(&mut session, &base, STRONG_INDUCTION);
    let second = check(&mut session, &base, STRONG_INDUCTION);

    assert_eq!(first.steps.len(), second.steps.len());
    assert_eq!(
        first.conclusion.prop(),
        second.conclusion.prop(),
        "replaying a script must produce the same interned proposition"
    );
    let rpn = session.kernel().rpn(first.conclusion.prop());
    assert_eq!(rpn, session.kernel().rpn(second.conclusion.prop()));
}

#[test]
fn a_session_checks_an_import_once() {
    let base = library();
    let mut session = Session::new();
    check(&mut session, &base, BOUNDED_PREFIX_CLOSED_SPLIT);
    let after_first = session.cached_imports();
    assert!(after_first > 0, "the first script must populate the cache");

    // The client imports one module the first script already checked plus two
    // of its own, so the cache grows by exactly the new ones.
    check(&mut session, &base, STRONG_INDUCTION);
    let after_client = session.cached_imports();
    assert!(
        after_client > after_first,
        "a new script may add imports, never drop them"
    );

    // Repeating the client must add nothing: every import is reused.
    check(&mut session, &base, STRONG_INDUCTION);
    assert_eq!(
        session.cached_imports(),
        after_client,
        "repeating a script must reuse every import it has"
    );
}

#[test]
fn scripts_that_mismatched_under_a_shared_kernel_still_check() {
    // Regression: with a shared kernel these two used to fail with
    // "check failed" -- expected and proved printing identically -- because the
    // cached replay and the fresh elaboration disagreed on a term.
    let base = library();
    let mut session = Session::with_gvn();
    let module = check(&mut session, &base, BOUNDED_PREFIX_CLOSED_SPLIT);
    let client = check(&mut session, &base, STRONG_INDUCTION);
    assert!(module.conclusion.is_closed());
    assert!(client.conclusion.is_closed());
}
