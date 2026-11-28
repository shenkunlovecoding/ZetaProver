//! Untrusted tooling for ZetaProver: term parsing, display and flat proof
//! scripts.
//!
//! Nothing in this crate is part of the trusted kernel.  Theorem values are
//! created exclusively by kernel rules: a script step goes through
//! [`script::execute`], and the derived-rule macros in [`macros`] are thin
//! expansions of the same primitive calls.  This crate can only *call* the
//! kernel; it cannot construct a theorem.
//!
//! Bracket abstraction ([`term_text`]'s `λx. body` surface syntax) is also
//! untrusted elaboration: it compiles a lambda into `I`, `K`, `B`, `C`, `S`, `Φ`
//! terms before the kernel ever sees them.

#![forbid(unsafe_code)]

mod bracket;
pub mod display;
pub mod macros;
pub mod rules;
pub mod script;
pub mod term_text;

pub use display::pretty;
pub use macros::{
    assume_exists, deduct_hyp, ex_elim_infer, exists_intro, fold_pred, generalize_as,
    instantiate_mp, nat_ind, rewrite_then_mp, unfold_exists, unfold_i, unfold_phi, unfold_pred,
    Expansion, PrimitiveCall,
};
pub use rules::{
    axiom_arity, is_classical_axiom, is_inference_rule, is_known_rule, is_macro, rule_arity,
    rule_kind, AxiomInfo, InferenceInfo, MacroInfo, RuleKind, AXIOMS, INFERENCE_RULES, MACROS,
};
pub use script::{
    execute, execute_with_base, parse_script, Call, Check, ExecError, ExecutedStep, Execution,
    ImportBinding, ImportDef, ParseError, Script, Session, Step, TermDef,
};
pub use term_text::{intern, intern_scoped, parse_term, AtomScope, TermExpr, TermParseError};
