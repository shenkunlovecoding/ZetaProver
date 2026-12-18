//! Trusted mode checker for the Z2 separation and replacement schemas.
//!
//! Separation and replacement are not sound for an arbitrary predicate of
//! sort `Set -> Prop` or relation of sort `Set -> Set -> Prop`: the predicate
//! must be *first-order definable* in the language of set theory.  This module
//! decides a syntactic sufficient-and-necessary fragment: after restricted
//! head reduction of saturated `I`/`K`/`B`/`C`/`S` applications, the formula
//! may use only membership, set/proposition equality, `False`, implication,
//! conjunction, disjunction and first-order quantification over sets, with
//! set terms restricted to verified set parameters or currently bound
//! internal variables.
//!
//! Everything here is trusted.  The checker is deliberately small and
//! iterative (explicit work stack, no recursive term traversal):
//!
//! * head reduction uses only the five combinator equations, repeatedly at
//!   the root and preserving extra arguments;
//! * every internal quantifier variable is a freshly minted arena atom, and
//!   acceptance is by atom identity, never by display name;
//! * a node budget ([`MODE_NODE_BUDGET`]) and a reduction-step budget
//!   ([`MODE_REDUCTION_BUDGET`]) bound the work; exhausting either returns
//!   [`ErrorKind::ModeBudgetExceeded`] and produces no partial result.

use std::collections::HashSet;
use std::rc::Rc;

use crate::error::{Error, ErrorKind};
use crate::kernel::Consts;
use crate::term::{Arena, AtomId, TermId};

/// Maximum number of term nodes the mode checker may visit in one call.
pub(crate) const MODE_NODE_BUDGET: usize = 10_000;

/// Maximum number of restricted combinator reduction steps in one call.
pub(crate) const MODE_REDUCTION_BUDGET: usize = 10_000;

/// Shared resource budget for one mode-check invocation.
pub(crate) struct ModeBudget {
    nodes: usize,
    reductions: usize,
}

impl ModeBudget {
    pub(crate) fn new() -> Self {
        Self {
            nodes: MODE_NODE_BUDGET,
            reductions: MODE_REDUCTION_BUDGET,
        }
    }

    pub(crate) fn spend_node(&mut self) -> Result<(), Error> {
        if self.nodes == 0 {
            return Err(Error::new(
                ErrorKind::ModeBudgetExceeded,
                format!("mode checker node budget ({MODE_NODE_BUDGET}) exceeded"),
            ));
        }
        self.nodes -= 1;
        Ok(())
    }

    fn spend_reduction(&mut self) -> Result<(), Error> {
        if self.reductions == 0 {
            return Err(Error::new(
                ErrorKind::ModeBudgetExceeded,
                format!("mode checker reduction-step budget ({MODE_REDUCTION_BUDGET}) exceeded"),
            ));
        }
        self.reductions -= 1;
        Ok(())
    }
}

/// Persistent set of internal quantifier variables currently in scope.
type Env = Option<Rc<EnvNode>>;

struct EnvNode {
    atom: AtomId,
    parent: Env,
}

fn env_push(parent: &Env, atom: AtomId) -> Env {
    Some(Rc::new(EnvNode {
        atom,
        parent: parent.clone(),
    }))
}

fn env_contains(mut env: &Env, atom: AtomId) -> bool {
    while let Some(node) = env {
        if node.atom == atom {
            return true;
        }
        env = &node.parent;
    }
    false
}

/// Atom identities of the fixed vocabulary compared during checking.
struct Heads {
    falsity: AtomId,
    mem: AtomId,
    eq: AtomId,
    imp: AtomId,
    and: AtomId,
    or: AtomId,
    forall: AtomId,
    exists: AtomId,
    comb_i: AtomId,
    comb_k: AtomId,
    comb_b: AtomId,
    comb_c: AtomId,
    comb_s: AtomId,
}

/// The iterative first-order formula checker.
pub(crate) struct ModeChecker<'a> {
    arena: &'a mut Arena,
    heads: Heads,
    external_sets: HashSet<AtomId>,
    budget: ModeBudget,
}

enum Work {
    Formula { term: TermId, env: Env },
}

impl<'a> ModeChecker<'a> {
    pub(crate) fn new(
        arena: &'a mut Arena,
        consts: Consts,
        external_sets: HashSet<AtomId>,
        budget: ModeBudget,
    ) -> Self {
        let head = |term: TermId| {
            arena
                .as_atom(term)
                .expect("built-in vocabulary constants are atomic")
        };
        let heads = Heads {
            falsity: head(consts.falsity),
            mem: head(consts.mem),
            eq: head(consts.eq),
            imp: head(consts.imp),
            and: head(consts.and),
            or: head(consts.or),
            forall: head(consts.forall),
            exists: head(consts.exists),
            comb_i: head(consts.comb_i),
            comb_k: head(consts.comb_k),
            comb_b: head(consts.comb_b),
            comb_c: head(consts.comb_c),
            comb_s: head(consts.comb_s),
        };
        Self {
            arena,
            heads,
            external_sets,
            budget,
        }
    }

    /// Applies `predicate` to `arity` fresh internal Set atoms and checks the
    /// resulting formula.  The fresh atoms start out in scope so the predicate
    /// body may mention its arguments.
    pub(crate) fn check_predicate_application(
        &mut self,
        predicate: TermId,
        arity: usize,
    ) -> Result<(), Error> {
        let mut args = Vec::with_capacity(arity);
        let mut env: Env = None;
        for _ in 0..arity {
            let fresh = self.arena.fresh_atom("mode");
            let atom = self.arena.as_atom(fresh).expect("a fresh atom is atomic");
            env = env_push(&env, atom);
            args.push(fresh);
        }
        let applied = self.arena.app(predicate, &args);
        self.check_formula(applied, env)
    }

    /// Checks one formula iteratively with an explicit work stack.
    fn check_formula(&mut self, term: TermId, env: Env) -> Result<(), Error> {
        let mut stack = vec![Work::Formula { term, env }];
        while let Some(Work::Formula { term, env }) = stack.pop() {
            self.budget.spend_node()?;
            let reduced = self.head_reduce(term)?;

            if let Some(atom) = self.arena.as_atom(reduced) {
                if atom == self.heads.falsity {
                    continue;
                }
                return Err(self.not_formula(reduced, "only `False` is an allowed atomic formula"));
            }

            let (head, args) = self
                .arena
                .as_app(reduced)
                .expect("reduced term is atomic or an application");
            let args = args.to_vec();

            if head == self.heads.mem {
                if args.len() != 2 {
                    return Err(self.not_formula(
                        reduced,
                        "membership must be applied to exactly two set terms",
                    ));
                }
                self.check_set_term(args[0], &env)?;
                self.check_set_term(args[1], &env)?;
            } else if head == self.heads.eq {
                if args.len() != 2 {
                    return Err(self
                        .not_formula(reduced, "equality must be applied to exactly two operands"));
                }
                let left = self.head_reduce(args[0])?;
                let right = self.head_reduce(args[1])?;
                let left_set = self.is_set_term(left, &env);
                let right_set = self.is_set_term(right, &env);
                match (left_set, right_set) {
                    (true, true) => {
                        self.budget.spend_node()?;
                        self.budget.spend_node()?;
                    }
                    (true, false) | (false, true) => {
                        return Err(
                            self.not_formula(reduced, "equality mixes a set term with a formula")
                        );
                    }
                    (false, false) => {
                        stack.push(Work::Formula {
                            term: right,
                            env: env.clone(),
                        });
                        stack.push(Work::Formula { term: left, env });
                    }
                }
            } else if head == self.heads.imp || head == self.heads.and || head == self.heads.or {
                if args.len() != 2 {
                    return Err(self.not_formula(
                        reduced,
                        "logical connective must be applied to exactly two formulas",
                    ));
                }
                stack.push(Work::Formula {
                    term: args[1],
                    env: env.clone(),
                });
                stack.push(Work::Formula { term: args[0], env });
            } else if head == self.heads.forall || head == self.heads.exists {
                if args.len() != 1 {
                    return Err(self.not_formula(
                        reduced,
                        "quantifier must be applied to exactly one predicate",
                    ));
                }
                let fresh = self.arena.fresh_atom("mode");
                let fresh_atom = self.arena.as_atom(fresh).expect("a fresh atom is atomic");
                let applied = self.arena.app(args[0], &[fresh]);
                let child_env = env_push(&env, fresh_atom);
                stack.push(Work::Formula {
                    term: applied,
                    env: child_env,
                });
            } else {
                return Err(
                    self.not_formula(reduced, "formula head is not in the first-order whitelist")
                );
            }
        }
        Ok(())
    }

    /// Reduces saturated `I`/`K`/`B`/`C`/`S` redexes at the root only,
    /// preserving extra arguments, until the root is no longer a redex.
    fn head_reduce(&mut self, mut term: TermId) -> Result<TermId, Error> {
        loop {
            let Some((head, args_slice)) = self.arena.as_app(term) else {
                return Ok(term);
            };
            let args = args_slice.to_vec();

            let is_redex = (head == self.heads.comb_i && !args.is_empty())
                || (head == self.heads.comb_k && args.len() >= 2)
                || (head == self.heads.comb_b && args.len() >= 3)
                || (head == self.heads.comb_c && args.len() >= 3)
                || (head == self.heads.comb_s && args.len() >= 3);
            if !is_redex {
                return Ok(term);
            }
            self.budget.spend_reduction()?;

            let reduced = if head == self.heads.comb_i {
                self.arena.app(args[0], &args[1..])
            } else if head == self.heads.comb_k {
                self.arena.app(args[0], &args[2..])
            } else if head == self.heads.comb_b {
                let gx = self.arena.app(args[1], &[args[2]]);
                let mut new_args = Vec::with_capacity(args.len() - 2);
                new_args.push(gx);
                new_args.extend_from_slice(&args[3..]);
                self.arena.app(args[0], &new_args)
            } else if head == self.heads.comb_c {
                let mut new_args = Vec::with_capacity(args.len() - 1);
                new_args.push(args[2]);
                new_args.push(args[1]);
                new_args.extend_from_slice(&args[3..]);
                self.arena.app(args[0], &new_args)
            } else {
                // S f g x rest -> (f x (g x)) rest
                let gx = self.arena.app(args[1], &[args[2]]);
                let mut new_args = Vec::with_capacity(args.len() - 1);
                new_args.push(args[2]);
                new_args.push(gx);
                new_args.extend_from_slice(&args[3..]);
                self.arena.app(args[0], &new_args)
            };
            term = reduced;
        }
    }

    fn is_set_term(&self, reduced: TermId, env: &Env) -> bool {
        let Some(atom) = self.arena.as_atom(reduced) else {
            return false;
        };
        self.external_sets.contains(&atom) || env_contains(env, atom)
    }

    fn check_set_term(&mut self, term: TermId, env: &Env) -> Result<(), Error> {
        self.budget.spend_node()?;
        let reduced = self.head_reduce(term)?;
        if self.is_set_term(reduced, env) {
            Ok(())
        } else {
            Err(Error::new(
                ErrorKind::NotFirstOrder,
                format!(
                    "set term `{}` is not a verified set parameter or bound variable",
                    self.arena.rpn(reduced)
                ),
            ))
        }
    }

    fn not_formula(&self, term: TermId, reason: &str) -> Error {
        Error::new(
            ErrorKind::NotFirstOrder,
            format!(
                "`{}` is not a first-order set-theory formula: {reason}",
                self.arena.rpn(term)
            ),
        )
    }
}
