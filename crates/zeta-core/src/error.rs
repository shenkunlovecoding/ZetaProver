//! Kernel errors.
//!
//! Errors are deliberately *diagnostic only*: they never produce a theorem and
//! never leak a half-built proof object.

use std::fmt;

/// Category of a kernel rejection.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ErrorKind {
    /// A theorem value was produced by a different [`crate::Kernel`].
    ForeignTheorem,
    /// Modus ponens expected an implication.
    NotImplication,
    /// The antecedent of the implication did not match the supplied theorem.
    MpMismatch,
    /// A rewrite expected an equational theorem.
    NotEquality,
    /// The left-hand side of the equation does not occur in the target.
    RewriteNoMatch,
    /// A rewrite path descends past a leaf or past the last argument.
    PathOutOfRange,
    /// A rewrite path points at a different subterm than the equation's LHS.
    PathMismatch,
    /// A proposition violated the intended simply typed signature.
    IllSorted,
    /// Universal generalization was asked to bind a non-atom or a reserved
    /// constant, or to use an application as the eigenparameter.
    NotAParameter,
    /// The theorem is not the predicate applied to the eigenparameter.
    NotAnInstance,
    /// The eigenparameter occurs in the predicate or in an undischarged
    /// hypothesis.
    NotFresh,
    /// `deduct` was asked to discharge a proposition that is not an
    /// undischarged hypothesis of the derivation.
    NotAHypothesis,
    /// A separation/replacement predicate did not pass the first-order mode
    /// checker: it used a non-set free parameter, an opaque predicate, an
    /// unsupported head or arity, a function/mixed equality, or a residual
    /// combinator term.
    NotFirstOrder,
    /// The separation/replacement mode checker exceeded its fixed node or
    /// combinator-reduction budget.
    ModeBudgetExceeded,
    /// A derivation with undischarged hypotheses was used where a closed
    /// theorem is required.
    OpenDerivation,
}

/// A rejected kernel operation, with a human-readable explanation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Error {
    kind: ErrorKind,
    detail: String,
}

impl Error {
    pub(crate) fn new(kind: ErrorKind, detail: impl Into<String>) -> Self {
        Self {
            kind,
            detail: detail.into(),
        }
    }

    /// The category of the failure.
    pub fn kind(&self) -> ErrorKind {
        self.kind
    }

    /// Human-readable detail, including canonical RPN renderings.
    pub fn detail(&self) -> &str {
        &self.detail
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.detail)
    }
}

impl std::error::Error for Error {}
