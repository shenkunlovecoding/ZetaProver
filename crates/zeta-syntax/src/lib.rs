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
mod execution;
mod import_bindings;
mod import_exports;
mod import_replay;
mod inline;
pub mod macros;
mod proof_dag;
mod replay_state;
pub mod rules;
pub mod script;
mod script_ast;
mod script_call;
mod script_executor;
mod script_parser;
mod target_check;
pub mod term_text;

pub use display::pretty;
pub use execution::{ExecutedStep, Execution, ProofDag, ProofDagNode};
pub use inline::{inline_file, inline_with_base, InlineError};
pub use macros::{
    assume_exists, deduct_hyp, ex_elim_infer, exists_intro, fold_pred, generalize_as,
    instantiate_mp, nat_ind, rewrite_then_mp, unfold_exists, unfold_i, unfold_phi, unfold_pred,
    Expansion, PrimitiveCall,
};
pub use rules::{
    axiom_arity, import_allowed, is_classical_axiom, is_inference_rule, is_known_rule, is_macro,
    rule_allowed_in, rule_arity, rule_kind, rule_required_theory, theory_name, AxiomInfo,
    InferenceInfo, MacroInfo, RuleKind, AXIOMS, INFERENCE_RULES, MACROS,
};
pub use script::{
    execute, execute_with_base, parse_script, Call, Check, ExecError, ImportBinding, ImportDef,
    ParseError, Script, Session, Step, TermDef,
};
pub use script_ast::SpecializeArg;
pub use term_text::{intern, intern_scoped, parse_term, AtomScope, TermExpr, TermParseError};
