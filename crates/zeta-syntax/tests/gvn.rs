//! GVN at the script level: the same proof must check to the same theorem.
//!
//! The kernel-level guarantees are tested in `zeta-core/tests/gvn.rs`; this file
//! pins the end-to-end property on a real library client, which exercises
//! imports, macro expansion, `deduct` and the final `check` directive.

use std::path::Path;

use zeta_core::Kernel;
use zeta_syntax::{execute_with_base, parse_script};

fn run(source: &str, base: &Path, gvn: bool) -> (usize, String, u64) {
    let script = parse_script(source).expect("script parses");
    let mut kernel = Kernel::new();
    if gvn {
        kernel.enable_gvn();
    }
    let execution = execute_with_base(&script, &mut kernel, base).expect("script checks");
    (
        execution.steps.len(),
        kernel.rpn(execution.conclusion.prop()),
        kernel.gvn_stats().map(|stats| stats.hits).unwrap_or(0),
    )
}

#[test]
fn gvn_and_plain_agree_on_a_library_client() {
    // Two imports, macro expansion, four `deduct`s and a `check` target.
    const CLIENT: &str = include_str!("../../../examples/library/mul_expand_four.zp");
    let base = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/library");

    let (plain_steps, plain_prop, _) = run(CLIENT, &base, false);
    let (gvn_steps, gvn_prop, hits) = run(CLIENT, &base, true);

    assert_eq!(plain_steps, gvn_steps, "the trace must be identical");
    assert_eq!(plain_prop, gvn_prop, "the conclusion must be identical");
    assert!(hits > 0, "this client re-derives values, so GVN must hit");
}

#[test]
fn gvn_and_plain_agree_on_a_primitive_script() {
    const CORE: &str = include_str!("../../../examples/zero_plus_universal.zp");
    let base = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let (plain_steps, plain_prop, _) = run(CORE, &base, false);
    let (gvn_steps, gvn_prop, _) = run(CORE, &base, true);
    assert_eq!(plain_steps, gvn_steps);
    assert_eq!(plain_prop, gvn_prop);
}
