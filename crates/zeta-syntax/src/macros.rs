//! Untrusted derived-rule macros.
//!
//! Every macro here is pure *elaboration*: it performs a fixed sequence of
//! primitive kernel calls and returns those steps in order.  None of them can
//! construct a [`zeta_core::Thm`] directly, so a bug in this module can only
//! make the tool reject a valid proof — never accept an invalid one.
//!
//! The script executor uses the same expansion functions, records every
//! primitive step in the trace, and binds the source-level name to the last
//! step.  Consequently a proof written with macros and the same proof written
//! with primitive calls produce identical checked traces.

use zeta_core::{Error, Kernel, TermId, Thm};

/// One primitive kernel call produced by a macro expansion.
#[derive(Clone, Copy, Debug)]
pub struct PrimitiveCall {
    /// The primitive rule name (`ax_Phi`, `rewrite`, …).
    pub rule: &'static str,
    /// The theorem produced by that primitive call.
    pub thm: Thm,
}

/// A macro expansion: the primitive steps, in order.
#[derive(Clone, Debug)]
pub struct Expansion {
    /// Primitive calls; the last one is the result bound to the script name.
    pub calls: Vec<PrimitiveCall>,
}

impl Expansion {
    /// The final theorem of the expansion.
    pub fn result(&self) -> Thm {
        self.calls
            .last()
            .expect("an expansion always has at least one call")
            .thm
    }

    fn push(&mut self, rule: &'static str, thm: Thm) {
        self.calls.push(PrimitiveCall { rule, thm });
    }
}

/// `instantiate_mp(@∀p, p, x)` expands to
/// `ax_forall_inst(p, x); mp(@∀p, @inst)`.
pub fn instantiate_mp(
    kernel: &mut Kernel,
    univ: &Thm,
    pred: TermId,
    x: TermId,
) -> Result<Expansion, Error> {
    let inst = kernel.ax_forall_inst(pred, x)?;
    let result = kernel.mp(univ, &inst)?;
    let mut expansion = Expansion { calls: Vec::new() };
    expansion.push("ax_forall_inst", inst);
    expansion.push("mp", result);
    Ok(expansion)
}

/// `unfold_phi(@thm, f, g, h, x)` expands to
/// `ax_Phi(f, g, h, x); rewrite(@eq, @thm)`.
pub fn unfold_phi(
    kernel: &mut Kernel,
    target: &Thm,
    f: TermId,
    g: TermId,
    h: TermId,
    x: TermId,
) -> Result<Expansion, Error> {
    let equation = kernel.ax_phi(f, g, h, x)?;
    let result = kernel.rewrite(&equation, target)?;
    let mut expansion = Expansion { calls: Vec::new() };
    expansion.push("ax_Phi", equation);
    expansion.push("rewrite", result);
    Ok(expansion)
}

/// `unfold_i(@thm, x)` expands to `ax_I(x); rewrite(@eq, @thm)`.
pub fn unfold_i(kernel: &mut Kernel, target: &Thm, x: TermId) -> Result<Expansion, Error> {
    let equation = kernel.ax_i(x)?;
    let result = kernel.rewrite(&equation, target)?;
    let mut expansion = Expansion { calls: Vec::new() };
    expansion.push("ax_I", equation);
    expansion.push("rewrite", result);
    Ok(expansion)
}

/// `nat_ind(p, @base, @step)` expands to
/// `ax_nat_ind(p); mp(@base, @ind); mp(@step, @base_imp)`.
pub fn nat_ind(
    kernel: &mut Kernel,
    pred: TermId,
    base: &Thm,
    step: &Thm,
) -> Result<Expansion, Error> {
    let schema = kernel.ax_nat_ind(pred)?;
    let after_base = kernel.mp(base, &schema)?;
    let result = kernel.mp(step, &after_base)?;
    let mut expansion = Expansion { calls: Vec::new() };
    expansion.push("ax_nat_ind", schema);
    expansion.push("mp", after_base);
    expansion.push("mp", result);
    Ok(expansion)
}

/// `rewrite_then_mp(@a_eq_b, @premise, @implication)` expands to
/// `rewrite(@a_eq_b, @premise); mp(@rewritten, @implication)`.
pub fn rewrite_then_mp(
    kernel: &mut Kernel,
    equation: &Thm,
    premise: &Thm,
    implication: &Thm,
) -> Result<Expansion, Error> {
    let rewritten = kernel.rewrite(equation, premise)?;
    let result = kernel.mp(&rewritten, implication)?;
    let mut expansion = Expansion { calls: Vec::new() };
    expansion.push("rewrite", rewritten);
    expansion.push("mp", result);
    Ok(expansion)
}

#[cfg(test)]
mod tests {
    use super::*;
    use zeta_core::Kernel;

    fn natp(k: &mut Kernel, t: TermId) -> TermId {
        let c = k.consts();
        k.app(c.natp, &[t])
    }

    #[test]
    fn instantiate_mp_matches_the_expanded_proof() {
        let mut k = Kernel::new();
        let c = k.consts();
        let univ = k.ax_plus_0().expect("plus_0");
        let pred = k.plus_zero_pred();
        let expanded = {
            let inst = k.ax_forall_inst(pred, c.zero).expect("inst");
            k.mp(&univ, &inst).expect("mp")
        };
        let via_macro = instantiate_mp(&mut k, &univ, pred, c.zero).expect("macro");
        assert_eq!(via_macro.calls.len(), 2);
        assert_eq!(via_macro.calls[0].rule, "ax_forall_inst");
        assert_eq!(via_macro.calls[1].rule, "mp");
        assert_eq!(via_macro.result().prop(), expanded.prop());
    }

    #[test]
    fn unfold_phi_and_unfold_i_match_the_expanded_proof() {
        let mut k = Kernel::new();
        let c = k.consts();
        let x = k.atom("x");
        let p = k.plus_zero_pred();

        let univ = k.ax_plus_0().expect("plus_0");
        let inst = k.ax_forall_inst(p, x).expect("inst");
        let at_x = k.mp(&univ, &inst).expect("P x");

        let g = k.app(c.comb_c, &[c.plus, c.zero]);
        let a = k.app(c.comb_phi, &[c.eq, g, c.comb_i]);
        let expanded1 = {
            let eq = k.ax_phi(c.imp, c.natp, a, x).expect("Φ");
            k.rewrite(&eq, &at_x).expect("rewrite")
        };
        let m1 = unfold_phi(&mut k, &at_x, c.imp, c.natp, a, x).expect("macro");
        assert_eq!(m1.result().prop(), expanded1.prop());
        assert_eq!(m1.calls.len(), 2);

        let u2 = m1.result();
        let expanded2 = {
            let eq = k.ax_phi(c.eq, g, c.comb_i, x).expect("A");
            k.rewrite(&eq, &u2).expect("rewrite")
        };
        let m2 = unfold_phi(&mut k, &u2, c.eq, g, c.comb_i, x).expect("macro");
        assert_eq!(m2.result().prop(), expanded2.prop());

        // unfold_i on the next stage: C(+, 0, x) = x + 0.
        let u3 = {
            let eq = k.ax_c(c.plus, c.zero, x).expect("C");
            k.rewrite(&eq, &m2.result()).expect("rewrite")
        };
        let expanded3 = {
            let eq = k.ax_i(x).expect("I");
            k.rewrite(&eq, &u3).expect("rewrite")
        };
        let m3 = unfold_i(&mut k, &u3, x).expect("macro");
        assert_eq!(m3.calls.len(), 2);
        assert_eq!(m3.calls[0].rule, "ax_I");
        assert_eq!(m3.result().prop(), expanded3.prop());
    }

    #[test]
    fn rewrite_then_mp_matches_the_expanded_proof() {
        let mut k = Kernel::new();
        let c = k.consts();
        let z = c.zero;
        let i_z = k.app(c.comb_i, &[z]);
        let natp_z = natp(&mut k, z);
        let natp_iz = natp(&mut k, i_z);

        let i_eq = k.ax_i(z).expect("I 0 = 0");
        let sym = k.ax_eq_sym(i_z, z).expect("symmetry");
        let reverse = k.mp(&i_eq, &sym).expect("0 = I 0");
        let natp0 = k.ax_natp_0().expect("natp 0");
        let premise = k.rewrite(&reverse, &natp0).expect("natp (I 0)");
        assert_eq!(premise.prop(), natp_iz);

        let refl = k.ax_eq_refl(natp_z).expect("natp 0 = natp 0");
        let iff = k.ax_iff_left(natp_z, natp_z).expect("iff left");
        let implication = k.mp(&refl, &iff).expect("natp 0 → natp 0");

        let expanded = {
            let rewritten = k.rewrite(&i_eq, &premise).expect("rewrite");
            k.mp(&rewritten, &implication).expect("mp")
        };
        let via_macro = rewrite_then_mp(&mut k, &i_eq, &premise, &implication).expect("macro");
        assert_eq!(via_macro.calls.len(), 2);
        assert_eq!(via_macro.calls[0].rule, "rewrite");
        assert_eq!(via_macro.calls[1].rule, "mp");
        assert_eq!(via_macro.result().prop(), expanded.prop());
        assert_eq!(via_macro.result().prop(), natp_z);
    }
}
