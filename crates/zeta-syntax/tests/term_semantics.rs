use std::path::Path;

use zeta_core::Kernel;
use zeta_syntax::{execute, inline_with_base, parse_script, ExecError};

fn prove(source: &str) -> Result<String, ExecError> {
    let mut kernel = Kernel::new();
    let proof = execute(&parse_script(source).unwrap(), &mut kernel)?;
    Ok(kernel.rpn(proof.conclusion.prop()))
}

#[test]
fn order_sugar_respects_shadowing_before_and_after_inlining() {
    let reference = prove("p = ax_eq_refl(λf. (0 0 f))").unwrap();
    for op in ["≥", ">"] {
        let source = format!("p = ax_eq_refl(λ{op}. (0 0 {op}))");
        assert_eq!(prove(&source).unwrap(), reference);
        let flat = inline_with_base(&source, Path::new(".")).unwrap();
        assert_eq!(prove(&flat).unwrap(), reference);
    }
}

#[test]
fn bound_greater_equal_cannot_turn_strict_order_into_reflexivity() {
    let error = prove("p = ax_le_refl(0)\ncheck (< λ≥. (0 0 ≥))").unwrap_err();
    assert!(error.message.contains("check failed"));
}

#[test]
fn target_normalization_compares_atoms_on_either_side() {
    prove("p = ax_eq_refl(0)\ncheck ((0 I) 0 =)").unwrap();
    prove("p = ax_eq_refl((0 I))\ncheck (0 0 =)").unwrap();
    assert!(prove("p = ax_eq_refl(0)\ncheck (((0 succ) I) 0 =)").is_err());
}
