//! Untrusted tooling for ZetaProver: term parsing, display and flat proof
//! scripts.
//!
//! Nothing in this crate is part of the trusted kernel.  Theorem values are
//! created exclusively by kernel rules: a script step goes through
//! [`script::execute`], and the derived-rule macros in [`macros`] are thin
//! expansions of the same primitive calls.  This crate can only *call* the
//! kernel; it cannot construct a theorem.

#![forbid(unsafe_code)]

pub mod display;
pub mod macros;
pub mod rules;
pub mod script;
pub mod term_text;

pub use display::pretty;
pub use macros::{instantiate_mp, rewrite_then_mp, unfold_i, unfold_phi, Expansion, PrimitiveCall};
pub use rules::{
    axiom_arity, is_inference_rule, is_known_rule, is_macro, rule_arity, rule_kind, AxiomInfo,
    InferenceInfo, MacroInfo, RuleKind, AXIOMS, INFERENCE_RULES, MACROS,
};
pub use script::{
    execute, parse_script, Call, Check, ExecError, ExecutedStep, Execution, ParseError, Script,
    Step, TermDef,
};
pub use term_text::{intern, parse_term, TermExpr, TermParseError};
