//! Bracket abstraction: compile `λx. body` into the point-free combinator
//! vocabulary `I`, `K`, `B`, `C`, `Φ`.
//!
//! This module is **untrusted elaboration**.  It only builds terms; it never
//! constructs a [`zeta_core::Thm`].  A bug here can make the elaborator reject
//! a well-typed lambda or produce an ill-sorted term (which the kernel's sort
//! gate then rejects), but it cannot prove anything.
//!
//! The abstraction rules are the standard ones:
//!
//! ```text
//! [x] x           = I
//! [x] M           = K M                     if x ∉ M
//! [x] (M N)       = C ([x] M) N             if x ∈ M, x ∉ N
//! [x] (M N)       = B M ([x] N)             if x ∉ M, x ∈ N
//! [x] (M N)       = Φ ([x] M) I ([x] N)     if x ∈ M, x ∈ N
//! [x] (h a1 … an) = Φ (h a1 … a_{n-2}) ([x] a_{n-1}) ([x] a_n)
//!                                             when h and the earlier
//!                                             arguments do not mention x
//! ```
//!
//! The last rule is the optimized form that produces the canonical
//! `Φ(=, (+ 0), I)` for `λn. 0 + n = n` instead of an `Φ`/`B` chain.
//!
//! # Limitation: no `S`
//!
//! The kernel's `Φ` is specialized to proposition-valued results
//! (`Φ : (A -> B -> Prop) -> (Nat -> A) -> (Nat -> B) -> Nat -> Prop`).  It is
//! therefore enough for the predicates used by the prover, but it cannot
//! duplicate a *natural-number-valued* variable.  For example
//!
//! ```text
//! λn. n + n = n
//! ```
//!
//! needs a function-level duplicator (`S`), which the kernel deliberately does
//! not have.  The elaborator still produces a term (using `Φ` for the `+ n n`
//! application), and the kernel's sort gate rejects it when it is used.  Terms
//! that duplicate only at the proposition level (`λn. n = n`, `λn. p n → p n`)
//! are supported.

use zeta_core::{AtomId, Kernel, TermId};

/// Compiles `λvar. body` into a point-free term.
///
/// `var` must be an atomic term.  The result is checked to be free of `var`;
/// an internal bug that leaves the variable behind is reported as an error
/// rather than silently producing a term with a captured variable.
pub(crate) fn abstract_over(
    kernel: &mut Kernel,
    var: TermId,
    body: TermId,
) -> Result<TermId, String> {
    let var_atom = kernel
        .as_atom(var)
        .ok_or_else(|| "bracket abstraction requires an atomic lambda variable".to_owned())?;
    let result = abstract_term(kernel, var, var_atom, body)?;
    if occurs(kernel, result, var_atom) {
        return Err(format!(
            "bracket abstraction left the variable `{}` in the result",
            kernel.atom_name(var_atom)
        ));
    }
    Ok(result)
}

fn occurs(kernel: &Kernel, term: TermId, var: AtomId) -> bool {
    match kernel.as_app(term) {
        None => kernel.as_atom(term) == Some(var),
        Some((head, args)) => head == var || args.iter().any(|arg| occurs(kernel, *arg, var)),
    }
}

fn abstract_term(
    kernel: &mut Kernel,
    var: TermId,
    var_atom: AtomId,
    body: TermId,
) -> Result<TermId, String> {
    let consts = kernel.consts();

    if body == var {
        return Ok(consts.comb_i);
    }
    if !occurs(kernel, body, var_atom) {
        return Ok(kernel.app(consts.comb_k, &[body]));
    }

    let Some((head, args)) = kernel.as_app(body) else {
        // `body` is an atom different from `var`, so `occurs` was false.
        return Ok(kernel.app(consts.comb_k, &[body]));
    };
    let args = args.to_vec();
    let head_name = kernel.atom_name(head).to_owned();
    let head_term = kernel.atom(&head_name);

    // Optimized rule for an application whose last two arguments mention the
    // variable, while the head and the earlier arguments do not.  This is what
    // turns `λn. 0 + n = n` into `Φ(=, (+ 0), I)`.
    if head != var_atom && args.len() >= 2 {
        let split = args.len() - 2;
        let (prefix_args, last_two) = args.split_at(split);
        let left_has = occurs(kernel, last_two[0], var_atom);
        let right_has = occurs(kernel, last_two[1], var_atom);
        let prefix_has = prefix_args.iter().any(|arg| occurs(kernel, *arg, var_atom));
        if left_has && right_has && !prefix_has {
            let prefix = if prefix_args.is_empty() {
                head_term
            } else {
                kernel.app(head_term, prefix_args)
            };
            let left = abstract_term(kernel, var, var_atom, last_two[0])?;
            let right = abstract_term(kernel, var, var_atom, last_two[1])?;
            return Ok(kernel.app(consts.comb_phi, &[prefix, left, right]));
        }
    }

    // General binary abstraction on the last application of the spine.
    let last = args[args.len() - 1];
    let prefix = if args.len() == 1 {
        head_term
    } else {
        kernel.app(head_term, &args[..args.len() - 1])
    };
    let prefix_has = occurs(kernel, prefix, var_atom);
    let last_has = occurs(kernel, last, var_atom);

    match (prefix_has, last_has) {
        (true, true) => {
            let f = abstract_term(kernel, var, var_atom, prefix)?;
            let g = abstract_term(kernel, var, var_atom, last)?;
            Ok(kernel.app(consts.comb_phi, &[f, consts.comb_i, g]))
        }
        (true, false) => {
            let f = abstract_term(kernel, var, var_atom, prefix)?;
            Ok(kernel.app(consts.comb_c, &[f, last]))
        }
        (false, true) => {
            let g = abstract_term(kernel, var, var_atom, last)?;
            if g == consts.comb_i && kernel.term_is_function(prefix) {
                // η: B M I = M, but only when M is actually a function.
                // Without the sort check, λx. 0 x would silently become 0.
                Ok(prefix)
            } else {
                Ok(kernel.app(consts.comb_b, &[prefix, g]))
            }
        }
        (false, false) => Ok(kernel.app(consts.comb_k, &[body])),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zeta_core::Kernel;

    fn abstract_literal(src: &str) -> (Kernel, TermId) {
        // Small helper shared with term_text tests would be nicer, but keeping
        // the bracket tests independent makes failures easier to localize.
        let mut kernel = Kernel::new();
        let expr = crate::term_text::parse_term(src).expect("lambda syntax parses");
        let term = crate::term_text::intern(&mut kernel, &Default::default(), &expr)
            .expect("lambda elaborates");
        (kernel, term)
    }

    #[test]
    fn abstracts_zero_plus_identity() {
        let (kernel, term) = abstract_literal("λn. ((0 n +) n =)");
        assert_eq!(kernel.rpn(term), "(= (0 +) I Φ)");
    }

    #[test]
    fn eta_reduces_single_argument_predicates() {
        let (kernel, term) = abstract_literal("λn. (n natp)");
        assert_eq!(kernel.rpn(term), "natp");
    }

    #[test]
    fn abstracts_successor_composition() {
        let (mut kernel, p) = {
            let mut k = Kernel::new();
            let expr = crate::term_text::parse_term("λn. ((0 n +) n =)").unwrap();
            let p = crate::term_text::intern(&mut k, &Default::default(), &expr).unwrap();
            (k, p)
        };
        let expr = crate::term_text::parse_term("λn. ((n succ) $p)").unwrap();
        let mut env = std::collections::HashMap::new();
        env.insert("p".to_owned(), p);
        let term = crate::term_text::intern(&mut kernel, &env, &expr).unwrap();
        assert_eq!(kernel.rpn(term), "((= (0 +) I Φ) succ B)");
    }

    #[test]
    fn abstracts_implication_between_predicates() {
        let (mut kernel, p) = {
            let mut k = Kernel::new();
            let expr = crate::term_text::parse_term("λn. ((0 n +) n =)").unwrap();
            let p = crate::term_text::intern(&mut k, &Default::default(), &expr).unwrap();
            (k, p)
        };
        let expr = crate::term_text::parse_term("λn. ((n $p) ((n succ) $p) →)").unwrap();
        let mut env = std::collections::HashMap::new();
        env.insert("p".to_owned(), p);
        let term = crate::term_text::intern(&mut kernel, &env, &expr).unwrap();
        assert_eq!(
            kernel.rpn(term),
            "(→ (= (0 +) I Φ) ((= (0 +) I Φ) succ B) Φ)"
        );
    }

    #[test]
    fn nested_lambdas_do_not_leak_variables() {
        let (kernel, term) = abstract_literal("λn. λm. ((0 n +) m +)");
        // λn. λm. 0 + n + m = λn. 0 + n = (+ 0), because the sum is linear in
        // both variables.
        assert_eq!(kernel.rpn(term), "(+ (0 +) B)");
    }
}
