//! Regression for import-time substitution of a composite lambda predicate.
use std::path::Path;
use zeta_core::Kernel;
use zeta_syntax::{execute_with_base, parse_script, pretty};

#[test]
fn double_induction_accepts_composite_lambda_predicate() {
    let source = include_str!("../../../examples/library/double_induction_lambda_client.zp");
    let script = parse_script(source).expect("client parses");
    let mut kernel = Kernel::new();
    let base = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/library");
    let result = execute_with_base(&script, &mut kernel, &base).expect("client checks");
    assert!(result.conclusion.is_closed());
    assert_eq!(
        pretty(&kernel, result.conclusion.prop()),
        "∀n. (natp(n) → ∀m. (natp(m) → ((n + m) = (n + m))))"
    );
}
