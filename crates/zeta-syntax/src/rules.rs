//! Static description of the kernel's rule vocabulary.
//!
//! This table is used by the parser (to reject unknown rules early), by the
//! executor (to check arity), and by `zetaprover rules` (to print the action
//! space available to an AI proof generator).  It is **not** trusted: the
//! kernel is the authority on what is actually derivable.

use zeta_core::Theory;

/// Metadata for one axiom schema.
#[derive(Debug, Clone, Copy)]
pub struct AxiomInfo {
    /// Name used in proof scripts.
    pub name: &'static str,
    /// Number of term arguments.
    pub arity: usize,
    /// Full call signature with parameter names.
    pub signature: &'static str,
    /// One-line description.
    pub summary: &'static str,
}

/// Metadata for one primitive inference rule.
#[derive(Debug, Clone, Copy)]
pub struct InferenceInfo {
    /// Name used in proof scripts.
    pub name: &'static str,
    /// Number of arguments in the script call (theorem references, terms and
    /// paths all count).
    pub arity: usize,
    /// Full call signature.
    pub signature: &'static str,
    /// One-line description.
    pub summary: &'static str,
}

/// Metadata for one untrusted derived-rule macro.
#[derive(Debug, Clone, Copy)]
pub struct MacroInfo {
    /// Name used in proof scripts.
    pub name: &'static str,
    /// Number of arguments in the script call (minimum for `specialize`).
    pub arity: usize,
    /// Full call signature.
    pub signature: &'static str,
    /// The primitive steps the macro expands to, in order.
    pub expansion: &'static str,
    /// One-line description.
    pub summary: &'static str,
}

/// The public classification of a rule name in the script action space.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuleKind {
    /// A primitive inference rule implemented by the kernel.
    Inference,
    /// An axiom schema implemented by the kernel.
    Axiom,
    /// An untrusted derived-rule macro expanded by the executor.
    Macro,
}

/// The built-in axiom schemas.
pub const AXIOMS: &[AxiomInfo] = &[
    AxiomInfo {
        name: "ax_false_elim",
        arity: 1,
        signature: "ax_false_elim(p)",
        summary: "False → p (ex falso)",
    },
    AxiomInfo {
        name: "ax_eq_refl",
        arity: 1,
        signature: "ax_eq_refl(a)",
        summary: "a = a",
    },
    AxiomInfo {
        name: "ax_eq_sym",
        arity: 2,
        signature: "ax_eq_sym(a, b)",
        summary: "(a = b) → (b = a)",
    },
    AxiomInfo {
        name: "ax_eq_trans",
        arity: 3,
        signature: "ax_eq_trans(a, b, c)",
        summary: "(a = b) → (b = c) → (a = c)",
    },
    AxiomInfo {
        name: "ax_iff_left",
        arity: 2,
        signature: "ax_iff_left(p, q)",
        summary: "(p = q) → (p → q)",
    },
    AxiomInfo {
        name: "ax_iff_right",
        arity: 2,
        signature: "ax_iff_right(p, q)",
        summary: "(p = q) → (q → p)",
    },
    AxiomInfo {
        name: "ax_iff_intro",
        arity: 2,
        signature: "ax_iff_intro(p, q)",
        summary: "(p → q) → ((q → p) → (p = q)) (propositional extensionality)",
    },
    AxiomInfo {
        name: "ax_imp_1",
        arity: 2,
        signature: "ax_imp_1(p, q)",
        summary: "p → (q → p) (weakening / Hilbert A1)",
    },
    AxiomInfo {
        name: "ax_I",
        arity: 1,
        signature: "ax_I(x)",
        summary: "I x = x",
    },
    AxiomInfo {
        name: "ax_K",
        arity: 2,
        signature: "ax_K(x, y)",
        summary: "K x y = x",
    },
    AxiomInfo {
        name: "ax_B",
        arity: 3,
        signature: "ax_B(f, g, x)",
        summary: "B f g x = f (g x)",
    },
    AxiomInfo {
        name: "ax_C",
        arity: 3,
        signature: "ax_C(f, x, y)",
        summary: "C f x y = f y x",
    },
    AxiomInfo {
        name: "ax_S",
        arity: 3,
        signature: "ax_S(f, g, x)",
        summary: "S f g x = f x (g x)",
    },
    AxiomInfo {
        name: "ax_Phi",
        arity: 4,
        signature: "ax_Phi(f, g, h, x)",
        summary: "Φ f g h x = f (g x) (h x)",
    },
    AxiomInfo {
        name: "ax_natp_0",
        arity: 0,
        signature: "ax_natp_0()",
        summary: "natp 0",
    },
    AxiomInfo {
        name: "ax_natp_plus",
        arity: 2,
        signature: "ax_natp_plus(x, y)",
        summary: "natp x → natp y → natp (x + y)",
    },
    AxiomInfo {
        name: "ax_natp_succ",
        arity: 0,
        signature: "ax_natp_succ()",
        summary: "∀x. natp x → natp (succ x)",
    },
    AxiomInfo {
        name: "ax_plus_0",
        arity: 0,
        signature: "ax_plus_0()",
        summary: "∀x. natp x → x + 0 = x",
    },
    AxiomInfo {
        name: "ax_plus_succ",
        arity: 2,
        signature: "ax_plus_succ(x, y)",
        summary: "natp x → natp y → x + succ y = succ (x + y)",
    },
    AxiomInfo {
        name: "ax_mul_0",
        arity: 1,
        signature: "ax_mul_0(x)",
        summary: "x * 0 = 0",
    },
    AxiomInfo {
        name: "ax_mul_succ",
        arity: 2,
        signature: "ax_mul_succ(x, y)",
        summary: "natp x → natp y → x * succ y = x + x * y",
    },
    AxiomInfo {
        name: "ax_natp_mul",
        arity: 2,
        signature: "ax_natp_mul(x, y)",
        summary: "natp x → natp y → natp (x * y)",
    },
    AxiomInfo {
        name: "ax_succ_ne_zero",
        arity: 0,
        signature: "ax_succ_ne_zero()",
        summary: "succ 0 = 0 → False (special case)",
    },
    AxiomInfo {
        name: "ax_succ_injective",
        arity: 2,
        signature: "ax_succ_injective(x, y)",
        summary: "succ x = succ y → x = y",
    },
    AxiomInfo {
        name: "ax_le_refl",
        arity: 1,
        signature: "ax_le_refl(x)",
        summary: "x ≤ x",
    },
    AxiomInfo {
        name: "ax_le_zero",
        arity: 1,
        signature: "ax_le_zero(x)",
        summary: "0 ≤ x",
    },
    AxiomInfo {
        name: "ax_le_succ",
        arity: 1,
        signature: "ax_le_succ(x)",
        summary: "x ≤ succ x",
    },
    AxiomInfo {
        name: "ax_le_trans",
        arity: 3,
        signature: "ax_le_trans(x, y, z)",
        summary: "x ≤ y → y ≤ z → x ≤ z",
    },
    AxiomInfo {
        name: "ax_le_antisym",
        arity: 2,
        signature: "ax_le_antisym(x, y)",
        summary: "x ≤ y → y ≤ x → x = y",
    },
    AxiomInfo {
        name: "ax_le_succ_congr",
        arity: 2,
        signature: "ax_le_succ_congr(x, y)",
        summary: "x ≤ y → succ x ≤ succ y",
    },
    AxiomInfo {
        name: "ax_le_succ_reflect",
        arity: 2,
        signature: "ax_le_succ_reflect(x, y)",
        summary: "succ x ≤ succ y → x ≤ y",
    },
    AxiomInfo {
        name: "ax_lt_le_succ",
        arity: 2,
        signature: "ax_lt_le_succ(x, y)",
        summary: "x < y → succ x ≤ y",
    },
    AxiomInfo {
        name: "ax_le_succ_lt",
        arity: 2,
        signature: "ax_le_succ_lt(x, y)",
        summary: "succ x ≤ y → x < y",
    },
    AxiomInfo {
        name: "ax_not_lt_zero",
        arity: 1,
        signature: "ax_not_lt_zero(x)",
        summary: "x < 0 → False",
    },
    AxiomInfo {
        name: "ax_le_plus",
        arity: 3,
        signature: "ax_le_plus(x, y, z)",
        summary: "x ≤ y → x + z ≤ y + z",
    },
    AxiomInfo {
        name: "ax_le_plus_cancel",
        arity: 3,
        signature: "ax_le_plus_cancel(x, y, z)",
        summary: "x + z ≤ y + z → x ≤ y",
    },
    AxiomInfo {
        name: "ax_le_plus_left",
        arity: 3,
        signature: "ax_le_plus_left(x, y, z)",
        summary: "x ≤ y → z + x ≤ z + y",
    },
    AxiomInfo {
        name: "ax_le_plus_cancel_left",
        arity: 3,
        signature: "ax_le_plus_cancel_left(x, y, z)",
        summary: "z + x ≤ z + y → x ≤ y",
    },
    AxiomInfo {
        name: "ax_sub_0",
        arity: 1,
        signature: "ax_sub_0(a)",
        summary: "a - 0 = a",
    },
    AxiomInfo {
        name: "ax_sub_zero",
        arity: 1,
        signature: "ax_sub_zero(b)",
        summary: "0 - b = 0",
    },
    AxiomInfo {
        name: "ax_sub_succ",
        arity: 2,
        signature: "ax_sub_succ(a, b)",
        summary: "succ a - succ b = a - b",
    },
    AxiomInfo {
        name: "ax_natp_sub",
        arity: 2,
        signature: "ax_natp_sub(a, b)",
        summary: "natp a → natp b → natp (a - b)",
    },
    AxiomInfo {
        name: "ax_natp_succ_inv",
        arity: 1,
        signature: "ax_natp_succ_inv(x)",
        summary: "natp (succ x) → natp x",
    },
    AxiomInfo {
        name: "ax_natp_plus_inv",
        arity: 2,
        signature: "ax_natp_plus_inv(x, y)",
        summary: "natp (x + y) → natp x → natp y",
    },
    AxiomInfo {
        name: "ax_and_intro",
        arity: 2,
        signature: "ax_and_intro(p, q)",
        summary: "p → q → (p ∧ q)",
    },
    AxiomInfo {
        name: "ax_and_left",
        arity: 2,
        signature: "ax_and_left(p, q)",
        summary: "(p ∧ q) → p",
    },
    AxiomInfo {
        name: "ax_and_right",
        arity: 2,
        signature: "ax_and_right(p, q)",
        summary: "(p ∧ q) → q",
    },
    AxiomInfo {
        name: "ax_or_intro_left",
        arity: 2,
        signature: "ax_or_intro_left(p, q)",
        summary: "p → (p ∨ q)",
    },
    AxiomInfo {
        name: "ax_or_intro_right",
        arity: 2,
        signature: "ax_or_intro_right(p, q)",
        summary: "q → (p ∨ q)",
    },
    AxiomInfo {
        name: "ax_or_elim",
        arity: 3,
        signature: "ax_or_elim(p, q, r)",
        summary: "(p ∨ q) → (p → r) → (q → r) → r",
    },
    AxiomInfo {
        name: "ax_lem",
        arity: 1,
        signature: "ax_lem(p)",
        summary: "p ∨ ¬p (classical excluded middle)",
    },
    AxiomInfo {
        name: "ax_nat_ind",
        arity: 1,
        signature: "ax_nat_ind(p)",
        summary: "p 0 → (∀x. natp x → (p x → p (succ x))) → (∀x. natp x → p x)",
    },
    AxiomInfo {
        name: "ax_forall_inst",
        arity: 2,
        signature: "ax_forall_inst(p, x)",
        summary: "(∀p) → (p x)",
    },
    AxiomInfo {
        name: "ax_ex_intro",
        arity: 2,
        signature: "ax_ex_intro(p, x)",
        summary: "(p x) → (∃p)",
    },
    AxiomInfo {
        name: "ax_ext",
        arity: 2,
        signature: "ax_ext(a, b)",
        summary: "(∀x (x∈a ↔ x∈b)) → a=b (extensionality)",
    },
    AxiomInfo {
        name: "ax_empty",
        arity: 0,
        signature: "ax_empty()",
        summary: "∃e (∀x ¬(x∈e)) (empty set exists)",
    },
    AxiomInfo {
        name: "ax_pair",
        arity: 2,
        signature: "ax_pair(a, b)",
        summary: "∃p ∀x (x∈p ↔ (x=a ∨ x=b)) (pairing)",
    },
    AxiomInfo {
        name: "ax_sep",
        arity: 2,
        signature: "ax_sep(a, P)",
        summary: "∃b ∀x (x∈b ↔ (x∈a ∧ P(x))) (separation; P must be first-order definable)",
    },
    AxiomInfo {
        name: "ax_repl",
        arity: 2,
        signature: "ax_repl(a, R)",
        summary: "(∀x∈a ∃!y R(x,y)) → ∃b ∀y (y∈b ↔ ∃x∈a R(x,y)) (replacement; R must be first-order definable)",
    },
    AxiomInfo {
        name: "ax_union",
        arity: 1,
        signature: "ax_union(a)",
        summary: "∃u ∀x (x∈u ↔ ∃y∈a (x∈y)) (union)",
    },
    AxiomInfo {
        name: "ax_power",
        arity: 1,
        signature: "ax_power(a)",
        summary: "∃p ∀x (x∈p ↔ x⊆a) (power set)",
    },
    AxiomInfo {
        name: "ax_infinity",
        arity: 0,
        signature: "ax_infinity()",
        summary: "∃i Ind(i) (infinity: inductive set exists)",
    },
    AxiomInfo {
        name: "ax_foundation",
        arity: 1,
        signature: "ax_foundation(a)",
        summary: "(∃x (x∈a)) → ∃x∈a ¬∃y (y∈x ∧ y∈a) (foundation/regularity)",
    },
    AxiomInfo {
        name: "ax_choice",
        arity: 1,
        signature: "ax_choice(f)",
        summary: "(NonEmpty(f) ∧ PairwiseDisjoint(f)) → ∃c ∀a∈f ∃!x (x∈a ∧ x∈c) (choice; ZFC only)",
    },
];

/// The primitive inference rules.
pub const INFERENCE_RULES: &[InferenceInfo] = &[
    InferenceInfo {
        name: "mp",
        arity: 2,
        signature: "mp(@P, @P_implies_Q)",
        summary: "from ⊢ P and ⊢ P → Q, derive ⊢ Q",
    },
    InferenceInfo {
        name: "congr",
        arity: 2,
        signature: "congr(@a_eq_b, x)",
        summary: "from a = b, derive a x = b x (application congruence)",
    },
    InferenceInfo {
        name: "congr_fun",
        arity: 2,
        signature: "congr_fun(@a_eq_b, f)",
        summary: "from a = b, derive f a = f b (function congruence)",
    },
    InferenceInfo {
        name: "rewrite",
        arity: 2,
        signature: "rewrite(@a_eq_b, @phi_a)",
        summary: "rewrite the first root-first, left-to-right occurrence of the equation's LHS",
    },
    InferenceInfo {
        name: "rewrite_at",
        arity: 3,
        signature: "rewrite_at(@a_eq_b, @phi_a, (0 1))",
        summary: "rewrite the subterm at an explicit application path",
    },
    InferenceInfo {
        name: "forall_intro",
        arity: 3,
        signature: "forall_intro(p, x, @p_x)",
        summary: "generalize a proof of p x over a fresh parameter x",
    },
    InferenceInfo {
        name: "ex_elim",
        arity: 5,
        signature: "ex_elim(p, x, q, @exists_p, @p_x_imp_q)",
        summary: "eliminate ∃p through a fresh eigenparameter x (x∉p, x∉q, x∉Γ)",
    },
    InferenceInfo {
        name: "assume",
        arity: 1,
        signature: "assume(P)",
        summary: "introduce a temporary hypothesis (an open derivation)",
    },
    InferenceInfo {
        name: "deduct",
        arity: 2,
        signature: "deduct(@d, H)",
        summary: "discharge hypothesis H, yielding H → P",
    },
];

/// Untrusted derived-rule macros.
///
/// Each macro expands to the listed primitive kernel calls, in order, and keeps
/// the checked trace fully primitive.
pub const MACROS: &[MacroInfo] = &[
    MacroInfo {
        name: "exists_intro",
        arity: 3,
        signature: "exists_intro(p, x, @p_x)",
        expansion: "fold_pred(@p_x, p, x); ax_ex_intro(p, x); mp(@folded, @intro)",
        summary: "introduce a guarded existential using its exact witness predicate",
    },
    MacroInfo {
        name: "specialize",
        arity: 2,
        signature: "specialize(@thm, term_or_@proof, ...)",
        expansion: "inst for each term, mp for each @proof",
        summary: "Apply one or more explicit arguments from left to right",
    },
    MacroInfo {
        name: "witness",
        arity: 2,
        signature: "witness(@exists, x)",
        expansion: "assume_exists, unfold_exists",
        summary: "Assume the exact existential instance and return its unfolded body",
    },
    MacroInfo {
        name: "finish_witness",
        arity: 3,
        signature: "finish_witness(@exists, x, @body)",
        expansion: "deduct, ex_elim",
        summary: "Discharge a witness assumption and eliminate the existential",
    },
    MacroInfo {
        name: "assume_exists",
        arity: 2,
        signature: "assume_exists(@exists_p, x)",
        expansion: "read p from ∃p; assume(p x)",
        summary: "assume the exact predicate instance carried by an existential theorem",
    },
    MacroInfo {
        name: "ex_elim_infer",
        arity: 4,
        signature: "ex_elim_infer(x, q, @exists_p, @p_x_imp_q)",
        expansion: "read p from ∃p; ex_elim(p, x, q, @exists_p, @p_x_imp_q)",
        summary: "eliminate ∃ using its exact predicate; kernel freshness checks still apply",
    },
    MacroInfo {
        name: "unfold_exists",
        arity: 3,
        signature: "unfold_exists(@p_x, @exists_p, x)",
        expansion: "read p from ∃p; normalize p x; rewrite(@eq, @p_x)",
        summary: "unfold the exact witness predicate carried by an existential theorem",
    },
    MacroInfo {
        name: "deduct_hyp",
        arity: 2,
        signature: "deduct_hyp(@proof, @hypothesis)",
        expansion: "deduct(@proof, proposition(@hypothesis))",
        summary: "discharge the exact hypothesis carried by a theorem step",
    },
    MacroInfo {
        name: "instantiate_mp",
        arity: 3,
        signature: "instantiate_mp(@forall_p, p, x)",
        expansion: "ax_forall_inst(p, x); mp(@forall_p, @inst)",
        summary: "instantiate a universal theorem at a term and MP",
    },
    MacroInfo {
        name: "unfold_phi",
        arity: 5,
        signature: "unfold_phi(@thm, f, g, h, x)",
        expansion: "ax_Phi(f, g, h, x); rewrite(@eq, @thm)",
        summary: "unfold one Φ application in a theorem",
    },
    MacroInfo {
        name: "unfold_i",
        arity: 2,
        signature: "unfold_i(@thm, x)",
        expansion: "ax_I(x); rewrite(@eq, @thm)",
        summary: "unfold I x = x in a theorem",
    },
    MacroInfo {
        name: "exfalso",
        arity: 2,
        signature: "exfalso(@false, P)",
        expansion: "ax_false_elim(P); mp(@false, @elim)",
        summary: "derive any proposition from a checked False theorem",
    },
    MacroInfo {
        name: "deduct2",
        arity: 3,
        signature: "deduct2(@thm, H1, H2)",
        expansion: "deduct(@thm, H1); deduct(@deduct, H2)",
        summary: "discharge two hypotheses with two primitive deduct steps",
    },
    MacroInfo {
        name: "deduct_mp",
        arity: 3,
        signature: "deduct_mp(@premise, @implication, H)",
        expansion: "mp(@premise, @implication); deduct(@mp, H)",
        summary: "apply an implication to a premise and discharge its premise",
    },
    MacroInfo {
        name: "rewrite_then_mp",
        arity: 3,
        signature: "rewrite_then_mp(@a_eq_b, @premise, @implication)",
        expansion: "rewrite(@a_eq_b, @premise); mp(@rewritten, @implication)",
        summary: "rewrite a premise so that it matches an antecedent, then MP",
    },
    MacroInfo {
        name: "nat_ind",
        arity: 3,
        signature: "nat_ind(p, @base, @step)",
        expansion: "ax_nat_ind(p); mp(@base, @ind); mp(@step, @base_imp)",
        summary: "close an induction from p 0 and the quantified successor case",
    },
    MacroInfo {
        name: "iff_intro",
        arity: 2,
        signature: "iff_intro(@p_imp_q, @q_imp_p)",
        expansion: "ax_iff_intro(p, q); mp(@p_imp_q, @iff); mp(@q_imp_p, @forward)",
        summary: "combine both implications into a proposition equality p = q",
    },
    MacroInfo {
        name: "weaken",
        arity: 2,
        signature: "weaken(@thm, P)",
        expansion: "ax_imp_1(Q, P); mp(@thm, @ax)",
        summary: "derive P → Q from a checked proof of Q (vacuous implication)",
    },
    MacroInfo {
        name: "unfold_pred",
        arity: 3,
        signature: "unfold_pred(@thm, p, x)",
        expansion: "ax_eq_refl/ax_* + rewrite_at (p x = normal); rewrite(@eq, @thm)",
        summary: "replace p x by its I/K/B/C/S/Φ normal form in a theorem",
    },
    MacroInfo {
        name: "fold_pred",
        arity: 3,
        signature: "fold_pred(@thm, p, x)",
        expansion: "normalize p x; ax_eq_sym; mp; rewrite(@normal_eq_px, @thm)",
        summary: "replace the normal form of p x by p x in a theorem",
    },
    MacroInfo {
        name: "generalize",
        arity: 2,
        signature: "generalize(x, @thm)",
        expansion: "p = [x]thm; normalize p x; ax_eq_sym; mp; rewrite; forall_intro(p, x)",
        summary: "infer the predicate by bracket abstraction, fold the theorem and generalize",
    },
    MacroInfo {
        name: "generalize_as",
        arity: 3,
        signature: "generalize_as(p, x, @p_x)",
        expansion: "fold_pred(@p_x, p, x); forall_intro(p, x, @folded)",
        summary: "generalize an explicit predicate without inferring it from a large theorem",
    },
    MacroInfo {
        name: "inst",
        arity: 2,
        signature: "inst(@forall_p, x)",
        expansion: "ax_forall_inst(p, x); mp(@forall_p, @inst); normalize/unfold p x",
        summary: "instantiate a universal theorem (predicate inferred) and normalize",
    },
    MacroInfo {
        name: "normalize_term_eq",
        arity: 1,
        signature: "normalize_term_eq(term)",
        expansion: "ax_eq_refl; for each combinator redex: ax_*/congr; rewrite_at on RHS",
        summary: "prove term = beta normal form (at most 10000 reductions; no eta)",
    },
    MacroInfo {
        name: "normalize",
        arity: 1,
        signature: "normalize(@thm)",
        expansion: "for each I/K/B/C/S/Φ redex: ax_*/congr; rewrite_at",
        summary: "contract every combinator redex in the theorem's proposition",
    },
];

/// Whether an axiom is only valid under classical (two-valued) logic.
///
/// The script executor refuses to use these unless the enclosing script
/// declares `classical` at the top; the kernel itself only checks their sort.
pub fn is_classical_axiom(name: &str) -> bool {
    matches!(name, "ax_lem")
}

/// Upper-case display name of a theory, for diagnostics.
pub fn theory_name(theory: Theory) -> &'static str {
    match theory {
        Theory::Pa => "PA",
        Theory::Zf => "ZF",
        Theory::Zfc => "ZFC",
    }
}

/// Whether a script in `caller` theory may import a script declared in
/// `imported` theory.
///
/// `PA -> PA`; `ZF -> ZF`; `ZFC -> ZF` or `ZFC`.  The current source file's
/// declaration governs each edge, not the outermost importer.
pub fn import_allowed(caller: Theory, imported: Theory) -> bool {
    matches!(
        (caller, imported),
        (Theory::Pa, Theory::Pa)
            | (Theory::Zf, Theory::Zf)
            | (Theory::Zfc, Theory::Zf)
            | (Theory::Zfc, Theory::Zfc)
    )
}

fn is_pa_only_rule(name: &str) -> bool {
    name.starts_with("ax_natp_")
        || name.starts_with("ax_plus_")
        || name.starts_with("ax_mul_")
        || name.starts_with("ax_succ_")
        || name.starts_with("ax_le_")
        || name.starts_with("ax_lt_")
        || name.starts_with("ax_sub_")
        || matches!(name, "ax_not_lt_zero" | "ax_nat_ind" | "ax_Phi")
        || matches!(name, "nat_ind" | "unfold_phi")
}

/// Set-only axioms (Z1-Z3) restricted to ZF/ZFC.
fn is_set_only_rule(name: &str) -> bool {
    matches!(
        name,
        "ax_ext"
            | "ax_empty"
            | "ax_pair"
            | "ax_sep"
            | "ax_repl"
            | "ax_union"
            | "ax_power"
            | "ax_infinity"
            | "ax_foundation"
    )
}

/// Choice axiom reserved for ZFC only (Z4).
fn is_zfc_only_rule(name: &str) -> bool {
    matches!(name, "ax_choice")
}

/// Whether `rule` is available under the policy of `theory`.
///
/// Common logic, combinator and quantifier rules are available in every
/// theory.  PA arithmetic axioms, induction and the Nat-specific `Φ` fork are
/// PA-only; set axioms are available in ZF/ZFC; choice is reserved for ZFC.
pub fn rule_allowed_in(rule: &str, theory: Theory) -> bool {
    if is_pa_only_rule(rule) {
        return matches!(theory, Theory::Pa);
    }
    if is_zfc_only_rule(rule) {
        return matches!(theory, Theory::Zfc);
    }
    if is_set_only_rule(rule) {
        return !matches!(theory, Theory::Pa);
    }
    true
}

/// Human-readable theory requirement for a disallowed rule, if it is
/// restricted.  Common rules and unknown names return `None`.
pub fn rule_required_theory(rule: &str) -> Option<&'static str> {
    if is_pa_only_rule(rule) {
        Some("PA")
    } else if is_zfc_only_rule(rule) {
        Some("ZFC")
    } else if is_set_only_rule(rule) {
        Some("ZF or ZFC")
    } else {
        None
    }
}

/// Returns the arity of an axiom schema, or `None` if the name is unknown.
pub fn axiom_arity(name: &str) -> Option<usize> {
    AXIOMS
        .iter()
        .find(|info| info.name == name)
        .map(|info| info.arity)
}

/// Returns the public classification of a rule name.
pub fn rule_kind(name: &str) -> Option<RuleKind> {
    if INFERENCE_RULES.iter().any(|info| info.name == name) {
        Some(RuleKind::Inference)
    } else if MACROS.iter().any(|info| info.name == name) {
        Some(RuleKind::Macro)
    } else if AXIOMS.iter().any(|info| info.name == name) {
        Some(RuleKind::Axiom)
    } else {
        None
    }
}

/// Returns the number of script arguments (minimum for `specialize`).
///
/// This is the single arity table the parser checks against, so the advertised
/// vocabulary and the executable vocabulary cannot drift apart silently.
pub fn rule_arity(name: &str) -> Option<usize> {
    if let Some(info) = INFERENCE_RULES.iter().find(|info| info.name == name) {
        Some(info.arity)
    } else if let Some(info) = MACROS.iter().find(|info| info.name == name) {
        Some(info.arity)
    } else {
        axiom_arity(name)
    }
}

/// Returns whether `name` is a primitive inference rule.
pub fn is_inference_rule(name: &str) -> bool {
    matches!(rule_kind(name), Some(RuleKind::Inference))
}

/// Returns whether `name` is an untrusted derived-rule macro.
pub fn is_macro(name: &str) -> bool {
    matches!(rule_kind(name), Some(RuleKind::Macro))
}

/// Returns whether `name` is a known inference rule, axiom schema or macro.
pub fn is_known_rule(name: &str) -> bool {
    rule_kind(name).is_some()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::script::parse_script;

    #[test]
    fn signatures_and_arities_agree() {
        for info in AXIOMS {
            let inside = info
                .signature
                .split_once('(')
                .and_then(|(_, rest)| rest.strip_suffix(')'))
                .expect("signature has parentheses");
            let arity = if inside.trim().is_empty() {
                0
            } else {
                inside.split(',').count()
            };
            assert_eq!(arity, info.arity, "{}", info.name);
        }
    }

    #[test]
    fn every_advertised_rule_is_known() {
        for info in INFERENCE_RULES {
            assert_eq!(
                rule_kind(info.name),
                Some(RuleKind::Inference),
                "{}",
                info.name
            );
            assert_eq!(rule_arity(info.name), Some(info.arity), "{}", info.name);
        }
        for info in MACROS {
            assert_eq!(rule_kind(info.name), Some(RuleKind::Macro), "{}", info.name);
            assert_eq!(rule_arity(info.name), Some(info.arity), "{}", info.name);
        }
        for info in AXIOMS {
            assert_eq!(rule_kind(info.name), Some(RuleKind::Axiom), "{}", info.name);
            assert_eq!(rule_arity(info.name), Some(info.arity), "{}", info.name);
        }
    }

    #[test]
    fn forall_intro_is_in_the_public_rule_table() {
        assert_eq!(rule_kind("forall_intro"), Some(RuleKind::Inference));
        assert_eq!(rule_arity("forall_intro"), Some(3));
        assert!(is_known_rule("forall_intro"));

        // Unknown names are rejected by the same table.
        assert_eq!(rule_kind("ax_magic"), None);
        assert_eq!(rule_arity("ax_magic"), None);
        assert!(!is_known_rule("ax_magic"));
    }

    /// Sample argument lists for every non-axiom rule, in script syntax.
    fn sample_arguments(name: &str) -> Vec<&'static str> {
        match name {
            "mp" => vec!["@a", "@b"],
            "congr" => vec!["@a", "x"],
            "congr_fun" => vec!["@a", "x"],
            "rewrite" => vec!["@a", "@b"],
            "rewrite_at" => vec!["@a", "@b", "(0)"],
            "forall_intro" => vec!["x", "x", "@a"],
            "ex_elim" => vec!["x", "x", "(0 natp)", "@a", "@b"],
            "exists_intro" => vec!["x", "0", "@a"],
            "assume_exists" | "witness" | "specialize" => vec!["@a", "x"],
            "finish_witness" => vec!["@a", "x", "@b"],
            "unfold_exists" => vec!["@a", "@b", "x"],
            "deduct_hyp" => vec!["@a", "@b"],
            "ex_elim_infer" => vec!["x", "(0 natp)", "@a", "@b"],
            "assume" => vec!["(0 natp)"],
            "deduct" => vec!["@a", "(0 natp)"],
            "exfalso" => vec!["@a", "(0 natp)"],
            "deduct2" => vec!["@a", "(0 natp)", "(0 natp)"],
            "deduct_mp" => vec!["@a", "@b", "(0 natp)"],
            "instantiate_mp" => vec!["@a", "x", "x"],
            "unfold_phi" => vec!["@a", "x", "x", "x", "x"],
            "unfold_i" => vec!["@a", "x"],
            "rewrite_then_mp" => vec!["@a", "@b", "@c"],
            "nat_ind" => vec!["x", "@a", "@b"],
            "iff_intro" => vec!["@a", "@b"],
            "weaken" => vec!["@a", "(0 natp)"],
            "unfold_pred" => vec!["@a", "x", "x"],
            "fold_pred" => vec!["@a", "x", "x"],
            "generalize" => vec!["x", "@a"],
            "generalize_as" => vec!["natp", "x", "@a"],
            "inst" => vec!["@a", "x"],
            "normalize" => vec!["@a"],
            "normalize_term_eq" => vec!["0"],
            other => panic!("no sample arguments for {other}"),
        }
    }

    #[test]
    fn advertised_arities_match_the_parser() {
        let rules = INFERENCE_RULES
            .iter()
            .map(|info| (info.name, info.arity))
            .chain(MACROS.iter().map(|info| (info.name, info.arity)));
        for (name, arity) in rules {
            let args = sample_arguments(name);
            assert_eq!(
                args.len(),
                arity,
                "{name}: sample has {} args, table says {arity}",
                args.len()
            );

            let source = format!("p = {}({})\n", name, args.join(", "));
            parse_script(&source)
                .unwrap_or_else(|err| panic!("{name}: advertised arity does not parse: {err}"));

            let short = args[..arity - 1].join(", ");
            let source = format!("p = {}({short})\n", name);
            let err = parse_script(&source).expect_err("a short call must be rejected");
            assert!(
                err.message.contains(&format!("expects {arity} argument")),
                "{name}: unexpected error: {err}"
            );
        }
    }
}
