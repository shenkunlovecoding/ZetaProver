//! Simple-type ("sort") reconstruction for the untagged AST.
//!
//! The kernel stores no type tags on terms.  Instead, every proposition that
//! becomes a theorem is checked against the *intended simply typed reading* of
//! the vocabulary:
//!
//! ```text
//! False   : Prop
//! 0       : Nat
//! succ    : Nat -> Nat
//! +       : Nat -> Nat -> Nat
//! *       : Nat -> Nat -> Nat
//! natp    : Nat -> Prop
//! =       : A -> A -> Prop
//! →       : Prop -> Prop -> Prop
//! ∀       : (D -> Prop) -> Prop      (D = Nat in PA, Set in ZF/ZFC)
//! ∃       : (D -> Prop) -> Prop      (D = Nat in PA, Set in ZF/ZFC)
//! ∈       : Set -> Set -> Prop       (built-in only in ZF/ZFC)
//! ≤       : Nat -> Nat -> Prop
//! <       : Nat -> Nat -> Prop
//! -       : Nat -> Nat -> Nat
//! ∨       : Prop -> Prop -> Prop
//! ∧       : Prop -> Prop -> Prop
//! I       : A -> A
//! K       : A -> B -> A
//! B       : (B -> C) -> (A -> B) -> A -> C
//! C       : (A -> B -> C) -> B -> A -> C
//! S       : (A -> B -> C) -> (A -> B) -> A -> C
//! Φ       : (A -> B -> Prop) -> (Nat -> A) -> (Nat -> B) -> Nat -> Prop
//! ```
//!
//! The checker is a small first-order unification engine.  Polymorphic
//! constants (`=`, `I`, `K`, `B`, `C`, `S`, `Φ`) are instantiated with fresh type
//! variables at each occurrence.  Any other atom is a *parameter*: it is a
//! placeholder for one admissible, arbitrary value, so it receives a single
//! persistent type variable per [`crate::Kernel`] and must be used at one sort
//! throughout a proof.
//!
//! The checker can only reject; it never rewrites a term.  It exists to stop
//! obviously ill-sorted axiom instantiations such as `natp (natp 0)` or
//! `succ (natp 0)` at the kernel boundary, without reintroducing `term` /
//! `unop` / `binop` tags into the AST.
//!
//! A *failed* check is transactional.  The kernel journals the substitution
//! (see [`SortCtx`]) and the parameter-sort table before running the checker
//! and rolls both back on error, so a rejected theorem cannot pin a parameter's
//! sort (or refine an existing variable) and make a later, unrelated check fail.
//! The journal costs only the bindings a single check actually wrote, so the
//! rollback machinery is linear in that check's size rather than in the size of
//! the proof so far.
//!
//! This module is part of the trusted core: a bug that lets an ill-sorted
//! instantiation through would defeat the intended-model reading of the axiom
//! schemas.

use std::fmt;
use std::sync::Arc;

/// A simple type: base sorts (`Nat`, `Set`, `Prop`), arrows, and unification
/// variables.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Ty {
    /// The sort of `0`.
    Nat,
    /// The individual domain of ZF/ZFC: the sort of sets.
    Set,
    /// The sort of propositions.
    Prop,
    /// A unification variable.
    Var(u32),
    /// A function type. Shared so cloning a resolved sort does not rebuild a
    /// type tree (a frequent operation for ground-sort cache hits).
    Arrow(Arc<(Ty, Ty)>),
}

impl Ty {
    pub(crate) fn arrow(from: Ty, to: Ty) -> Self {
        Ty::Arrow(Arc::new((from, to)))
    }
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Ty::Nat => f.write_str("Nat"),
            Ty::Set => f.write_str("Set"),
            Ty::Prop => f.write_str("Prop"),
            Ty::Var(v) => write!(f, "?{v}"),
            Ty::Arrow(pair) => write!(f, "({} -> {})", pair.0, pair.1),
        }
    }
}

/// A rejected sort/type reconstruction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SortError {
    pub(crate) message: String,
}

impl SortError {
    pub(crate) fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
        }
    }
}

impl fmt::Display for SortError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

/// A savepoint in the [`SortCtx`] journal.
///
/// Marks are cheap (two integers): taking one never copies the substitution.
#[derive(Debug, Clone, Copy)]
pub(crate) struct SortMark {
    vars: usize,
    trail: usize,
}

/// Unification store for sort variables.
///
/// Variables are never discarded: a variable allocated while checking one
/// proposition stays in the store, but only variables reachable from a
/// parameter's persistent sort can affect later checks.
///
/// Rollback is journaled rather than snapshot-by-copy.  Every binding written
/// by [`SortCtx::unify`] pushes its previous value onto `trail`, so undoing a
/// transaction costs *only the writes it made*, not a copy of the whole
/// substitution. Cloning it on each rule application would be quadratic in
/// the number of variables allocated during the proof.
#[derive(Debug, Default)]
pub(crate) struct SortCtx {
    subst: Vec<Option<Ty>>,
    trail: Vec<u32>,
}

impl SortCtx {
    pub(crate) fn new() -> Self {
        Self {
            subst: Vec::new(),
            trail: Vec::new(),
        }
    }

    /// Allocates a fresh unification variable.
    pub(crate) fn fresh(&mut self) -> Ty {
        let var = self.subst.len() as u32;
        self.subst.push(None);
        Ty::Var(var)
    }

    /// Follows the substitution until reaching a non-variable or an unbound
    /// variable.
    pub(crate) fn resolve(&self, ty: &Ty) -> Ty {
        self.resolve_ref(ty).clone()
    }

    pub(crate) fn resolve_ref<'a>(&'a self, mut ty: &'a Ty) -> &'a Ty {
        while let Ty::Var(var) = ty {
            let Some(next) = self.subst[*var as usize].as_ref() else {
                break;
            };
            ty = next;
        }
        ty
    }

    /// Allocation indices depend on cache hits. Resolve nested bindings and
    /// number free variables by first occurrence within this diagnostic only.
    pub(crate) fn diagnostic(&self, ty: &Ty, names: &mut Vec<u32>) -> String {
        fn render(ctx: &SortCtx, ty: &Ty, names: &mut Vec<u32>, budget: &mut usize) -> String {
            // A shared substitution DAG can unfold into an exponential tree.
            if *budget == 0 {
                return "…".to_owned();
            }
            *budget -= 1;
            match ctx.resolve(ty) {
                Ty::Var(v) => {
                    let index = names.iter().position(|&x| x == v).unwrap_or_else(|| {
                        names.push(v);
                        names.len() - 1
                    });
                    format!("?{index}")
                }
                Ty::Arrow(pair) => format!(
                    "({} -> {})",
                    render(ctx, &pair.0, names, budget),
                    render(ctx, &pair.1, names, budget)
                ),
                base => base.to_string(),
            }
        }
        render(self, ty, names, &mut 128)
    }

    fn occurs(&self, var: u32, ty: &Ty) -> bool {
        match self.resolve_ref(ty) {
            Ty::Var(other) => *other == var,
            Ty::Arrow(pair) => self.occurs(var, &pair.0) || self.occurs(var, &pair.1),
            Ty::Nat | Ty::Set | Ty::Prop => false,
        }
    }

    /// Records a savepoint so that a failed check can be rolled back.
    pub(crate) fn mark(&self) -> SortMark {
        SortMark {
            vars: self.subst.len(),
            trail: self.trail.len(),
        }
    }

    /// Undoes every binding and every variable allocation made after `mark`.
    ///
    /// Variables allocated after the mark are popped; because a type can only
    /// mention variables that already existed when it was built, no surviving
    /// type can refer to a popped index.
    pub(crate) fn rollback(&mut self, mark: SortMark) {
        while self.trail.len() > mark.trail {
            let var = self.trail.pop().expect("trail length checked");
            self.subst[var as usize] = None;
        }
        self.subst.truncate(mark.vars);
    }

    /// Drops the journal entries of a committed transaction.
    ///
    /// Called only when no enclosing mark is live, so the discarded entries can
    /// never be needed for a rollback.
    pub(crate) fn commit(&mut self, mark: SortMark) {
        self.trail.truncate(mark.trail);
    }

    /// Only unbound representatives can be written, so the undo value is None.
    fn bind(&mut self, var: u32, ty: Ty) {
        assert!(self.subst[var as usize].is_none());
        self.trail.push(var);
        self.subst[var as usize] = Some(ty);
    }

    /// Unifies two types, recording bindings.
    pub(crate) fn unify(&mut self, left: &Ty, right: &Ty) -> Result<(), SortError> {
        if let (Ty::Arrow(a), Ty::Arrow(b)) = (left, right) {
            self.unify(&a.0, &b.0)?;
            return self.unify(&a.1, &b.1);
        }
        let left = self.resolve(left);
        let right = self.resolve(right);
        match (&left, &right) {
            (Ty::Nat, Ty::Nat) | (Ty::Set, Ty::Set) | (Ty::Prop, Ty::Prop) => Ok(()),
            (Ty::Var(a), Ty::Var(b)) if a == b => Ok(()),
            (Ty::Var(var), other) | (other, Ty::Var(var)) => {
                if self.occurs(*var, other) {
                    let rhs = self.diagnostic(other, &mut vec![*var]);
                    return Err(SortError::new(format!("infinite sort: ?0 = {rhs}")));
                }
                self.bind(*var, other.clone());
                Ok(())
            }
            (Ty::Arrow(a), Ty::Arrow(b)) => {
                self.unify(&a.0, &b.0)?;
                self.unify(&a.1, &b.1)
            }
            _ => {
                let mut names = Vec::new();
                let left = self.diagnostic(&left, &mut names);
                let right = self.diagnostic(&right, &mut names);
                Err(SortError::new(format!(
                    "sort mismatch: {left} is not {right}"
                )))
            }
        }
    }
}
