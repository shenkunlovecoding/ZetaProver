//! Public result models produced by checking proof scripts.

use std::collections::HashMap;

use zeta_core::{TermId, Thm};

/// A checked step, with its resulting proposition.
///
/// Steps replayed from an import keep their `NAME::` prefix; an import that a
/// previous import in the same run already checked is listed with an
/// `import/cached/` rule prefix instead of being replayed.
#[derive(Debug, Clone)]
pub struct ExecutedStep {
    /// Step name.
    pub name: String,
    /// Rule name.
    pub rule: String,
    /// Resulting proposition.
    pub prop: TermId,
    /// Undischarged hypotheses of the derivation at this step. Empty for a
    /// closed theorem.
    pub hypotheses: Vec<TermId>,
    /// One-based source line.
    pub line: usize,
}

/// The result of executing a script.
///
/// A successful execution always has a closed conclusion. Open intermediate
/// derivations are allowed only when discharged before the script ends.
#[derive(Debug, Clone)]
pub struct Execution {
    /// All checked steps, including steps replayed from imports.
    pub steps: Vec<ExecutedStep>,
    /// The last step's theorem; always closed.
    pub conclusion: Thm,
    /// Exact primitive-only provenance; absent when imports or macros occur.
    pub proof_dag: Option<ProofDag>,
    /// Conservative axiom-schema dependency list: stable-sorted and
    /// deduplicated.  It merges direct axiom calls, macro primitive traces,
    /// beta-import normalization traces and all transitive imports (including
    /// cached ones).  Only actual axiom schemas are listed.
    pub used_axioms: Vec<String>,
    /// Whether the derivation (including imports) used a classical axiom such
    /// as `ax_lem`.  Set-theory scripts allow classical reasoning by default,
    /// but the use is still recorded for imports and JSON output.
    pub uses_classical: bool,
}

/// Auditing metadata for a checked primitive-only script; not a proof certificate.
#[derive(Debug, Clone)]
pub struct ProofDag {
    /// Nodes in source order; parents are zero-based indices into this vector.
    pub nodes: Vec<ProofDagNode>,
    /// Index of the final checked conclusion.
    pub root: usize,
    /// Names visible to importers, mapped to exact derivation nodes.
    pub exports: HashMap<String, usize>,
}

/// One primitive theorem application and its explicit theorem inputs.
#[derive(Debug, Clone)]
pub struct ProofDagNode {
    /// Source-level theorem name.
    pub name: String,
    /// Primitive kernel rule.
    pub rule: String,
    /// Ordered theorem input indices.
    pub parents: Vec<usize>,
    /// Whether this derivation has no open assumptions.
    pub closed: bool,
}

/// A failure while executing a script.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExecError {
    /// One-based source line.
    pub line: usize,
    /// Step name, if the failure belongs to a step.
    pub step: Option<String>,
    /// Explanation.
    pub message: String,
    /// Number of steps that were checked successfully before the failure.
    pub completed: usize,
}

impl std::fmt::Display for ExecError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.step {
            Some(step) => write!(f, "line {}: step `{}`: {}", self.line, step, self.message),
            None => write!(f, "line {}: {}", self.line, self.message),
        }
    }
}

impl std::error::Error for ExecError {}
