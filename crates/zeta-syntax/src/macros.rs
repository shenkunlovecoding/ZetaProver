//! Untrusted derived-rule macros.
//!
//! Every macro here is pure *elaboration*: it performs a fixed sequence of
//! primitive kernel calls and returns those steps in order.  None of them can
//! construct a [`zeta_core::Thm`] directly, so a bug in this module can only
//! make the tool reject a valid proof — never accept an invalid one.
//! A failed multi-step expansion is not currently atomic: successful primitive
//! calls preceding the error may constrain parameter sorts in the same kernel.
//! Callers must discard that kernel after an expansion error rather than reuse
//! it under an assumption that all constraints were rolled back.
//!
//! The script executor uses the same expansion functions, records every
//! primitive step in the trace, and binds the source-level name to the last
//! step.  Consequently a proof written with macros and the same proof written
//! with primitive calls produce identical checked traces.

use std::collections::{HashMap, VecDeque};

use crate::display;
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

/// Returns the two sides of an implication `(→ p q)`.
fn implication_parts(kernel: &Kernel, prop: TermId) -> Result<(TermId, TermId), String> {
    let Some((head, args)) = kernel.as_app(prop) else {
        return Err(format!("expected an implication, got {}", kernel.rpn(prop)));
    };
    if kernel.atom_name(head) != "→" || args.len() != 2 {
        return Err(format!("expected an implication, got {}", kernel.rpn(prop)));
    }
    Ok((args[0], args[1]))
}

/// `iff_intro(@p_imp_q, @q_imp_p)` expands to
/// `ax_iff_intro(p, q); mp(@p_imp_q, @iff); mp(@q_imp_p, @forward)`.
///
/// The two propositions are recovered from the forward implication; the
/// backward premise is checked by the second `mp`.  The result is the
/// propositional equality `p = q`, so it composes with the existing
/// `ax_iff_left` / `ax_iff_right` eliminators.
pub fn iff_intro(kernel: &mut Kernel, forward: &Thm, backward: &Thm) -> Result<Expansion, String> {
    let (p, q) = implication_parts(kernel, forward.prop())?;
    let axiom = kernel
        .ax_iff_intro(p, q)
        .map_err(|err| format!("ax_iff_intro: {err}"))?;
    let after_forward = kernel
        .mp(forward, &axiom)
        .map_err(|err| format!("mp: {err}"))?;
    let result = kernel
        .mp(backward, &after_forward)
        .map_err(|err| format!("mp: {err}"))?;
    let mut expansion = Expansion { calls: Vec::new() };
    expansion.push("ax_iff_intro", axiom);
    expansion.push("mp", after_forward);
    expansion.push("mp", result);
    Ok(expansion)
}

/// `weaken(@thm, P)` expands to `ax_imp_1(Q, P); mp(@thm, @ax)`.
///
/// Given a checked proof of `Q`, this derives the vacuous implication
/// `P → Q`.  It fills the gap left by the primitive `deduct` rule, which can
/// only discharge a hypothesis already present in `Γ`.
pub fn weaken(kernel: &mut Kernel, thm: &Thm, proposition: TermId) -> Result<Expansion, String> {
    let conclusion = thm.prop();
    let axiom = kernel
        .ax_imp_1(conclusion, proposition)
        .map_err(|err| format!("ax_imp_1: {err}"))?;
    let result = kernel.mp(thm, &axiom).map_err(|err| format!("mp: {err}"))?;
    let mut expansion = Expansion { calls: Vec::new() };
    expansion.push("ax_imp_1", axiom);
    expansion.push("mp", result);
    Ok(expansion)
}

/// Returns the right-hand side of a proved equation.
fn equation_rhs(kernel: &Kernel, thm: &Thm) -> Result<TermId, String> {
    let Some((head, args)) = kernel.as_app(thm.prop()) else {
        return Err(format!(
            "expected an equation, got {}",
            kernel.rpn(thm.prop())
        ));
    };
    if kernel.atom_name(head) != "=" || args.len() != 2 {
        return Err(format!(
            "expected an equation, got {}",
            kernel.rpn(thm.prop())
        ));
    }
    Ok(args[1])
}

/// If `term` is an application whose head is a combinator and whose spine has
/// at least the rule arity, returns the axiom name, the arity and all spine
/// arguments.
///
/// Application nodes are flat spines, so `I f x` is `App(I, [f, x])`, not an
/// application of the subterm `I f`.  The normalizer handles this by reducing
/// the prefix with its `ax_*` equation and then applying the remaining
/// arguments with [`Kernel::congr`].
fn as_prefix_redex(kernel: &Kernel, term: TermId) -> Option<(&'static str, usize, Vec<TermId>)> {
    let (head, args) = kernel.as_app(term)?;
    let (rule, arity) = match kernel.atom_name(head) {
        "I" => ("ax_I", 1),
        "K" => ("ax_K", 2),
        "B" => ("ax_B", 3),
        "C" => ("ax_C", 3),
        "S" => ("ax_S", 3),
        "Φ" => ("ax_Phi", 4),
        _ => return None,
    };
    if args.len() < arity {
        return None;
    }
    Some((rule, arity, args.to_vec()))
}

/// Builds the axiom instance for one combinator prefix.
fn redex_axiom(kernel: &mut Kernel, rule: &str, args: &[TermId]) -> Result<Thm, String> {
    let result = match rule {
        "ax_I" => kernel.ax_i(args[0]),
        "ax_K" => kernel.ax_k(args[0], args[1]),
        "ax_B" => kernel.ax_b(args[0], args[1], args[2]),
        "ax_C" => kernel.ax_c(args[0], args[1], args[2]),
        "ax_S" => kernel.ax_s(args[0], args[1], args[2]),
        "ax_Phi" => kernel.ax_phi(args[0], args[1], args[2], args[3]),
        other => return Err(format!("unknown combinator axiom `{other}`")),
    };
    result.map_err(|err| format!("{rule}: {err}"))
}

/// Builds a proof that `term` reduces one step, including extra spine
/// arguments:
///
/// ```text
/// ax_*:      prefix = contractum
/// congr:     prefix extra1 = contractum extra1
/// congr:     prefix extra1 extra2 = contractum extra1 extra2
/// ```
///
/// The final equation's left-hand side is the whole original term, so it can
/// be used with `rewrite_at` at the term's path.
fn build_redex_expansion(kernel: &mut Kernel, term: TermId) -> Result<Option<Expansion>, String> {
    let Some((rule, arity, args)) = as_prefix_redex(kernel, term) else {
        return Ok(None);
    };
    let axiom = redex_axiom(kernel, rule, &args[..arity])?;
    let mut expansion = Expansion { calls: Vec::new() };
    expansion.push(rule, axiom);
    let mut equation = axiom;
    for extra in &args[arity..] {
        equation = kernel
            .congr(&equation, *extra)
            .map_err(|err| format!("congr: {err}"))?;
        expansion.push("congr", equation);
    }
    Ok(Some(expansion))
}

/// Finds the first reducible term in `term`, root-first, returning its path and
/// the subterm itself.
fn find_redex_path(
    kernel: &Kernel,
    term: TermId,
    path: &mut Vec<u32>,
) -> Option<(Vec<u32>, TermId)> {
    if as_prefix_redex(kernel, term).is_some() {
        return Some((path.clone(), term));
    }
    let (_, args) = kernel.as_app(term)?;
    for (index, arg) in args.iter().enumerate() {
        path.push(index as u32);
        if let Some(found) = find_redex_path(kernel, *arg, path) {
            return Some(found);
        }
        path.pop();
    }
    None
}

/// Prove `term = beta_normal_form(term)` using only primitive kernel calls.
///
/// Only saturated `I`, `K`, `B`, `C`, `S` and `Φ` redexes are contracted;
/// underapplied combinators remain unchanged. No eta or extensionality rule is
/// assumed. `max_reductions` bounds contractions, not memory, term size, or
/// primitive trace length; callers should impose their own resource limits.
/// An error is not atomic: successful primitive calls performed before the
/// error may have constrained parameter sorts in the kernel.
pub fn normalize_term_eq(
    kernel: &mut Kernel,
    term: TermId,
    max_reductions: usize,
) -> Result<Expansion, String> {
    Ok(normalize_term_eq_traced(kernel, term, max_reductions)?.0)
}

/// Normalize a term and record the actual theorem inputs of every primitive
/// call, as zero-based indices local to the returned expansion.
pub(crate) fn normalize_term_eq_traced(
    kernel: &mut Kernel,
    term: TermId,
    max_reductions: usize,
) -> Result<(Expansion, Vec<Vec<usize>>), String> {
    let mut expansion = Expansion { calls: Vec::new() };
    let mut parents = vec![vec![]];
    let mut equation_node = 0;
    let mut equation = kernel
        .ax_eq_refl(term)
        .map_err(|err| format!("ax_eq_refl: {err}"))?;
    expansion.push("ax_eq_refl", equation);
    for count in 0..=max_reductions {
        let current = equation_rhs(kernel, &equation)?;
        let Some((redex_path, subterm)) = find_redex_path(kernel, current, &mut Vec::new()) else {
            return Ok((expansion, parents));
        };
        if count == max_reductions {
            return Err(format!(
                "term normalization exceeded {max_reductions} reductions"
            ));
        }
        let redex = build_redex_expansion(kernel, subterm)?
            .ok_or_else(|| "internal error: redex could not be proved".to_owned())?;
        let axiom = redex.result();
        let redex_start = expansion.calls.len();
        for index in 0..redex.calls.len() {
            parents.push(if index == 0 {
                vec![]
            } else {
                vec![redex_start + index - 1]
            });
        }
        let redex_node = redex_start + redex.calls.len() - 1;
        expansion.calls.extend(redex.calls);
        let mut path = Vec::with_capacity(redex_path.len() + 1);
        path.push(1);
        path.extend(redex_path);
        equation = kernel
            .rewrite_at(&axiom, &equation, &path)
            .map_err(|err| format!("rewrite_at: {err}"))?;
        parents.push(vec![redex_node, equation_node]);
        equation_node = expansion.calls.len();
        expansion.push("rewrite_at", equation);
    }
    unreachable!("the bounded loop returns at its limit")
}

/// Computes a proof of `pred x = normal_form(pred x)`.
///
/// The proof is produced with primitive kernel calls only: an optional root
/// axiom, then `ax_*` / `congr` / `rewrite_at` for each nested redex.  Returns
/// the expansion, the instance `pred x`, and the normal form.
fn normalize_predicate(
    kernel: &mut Kernel,
    pred: TermId,
    arg: TermId,
) -> Result<(Expansion, TermId, TermId), String> {
    let (expansion, instance, normal, _) = normalize_predicate_traced(kernel, pred, arg)?;
    Ok((expansion, instance, normal))
}

/// One parent list per expansion step; `None` marks a step without a DAG node.
type ExpansionParents = Vec<Vec<Option<usize>>>;

/// Result of a traced predicate normalization: expansion, instance and normal
/// forms plus the per-step parent lists.
type NormalizePredicate = (Expansion, TermId, TermId, ExpansionParents);

fn normalize_predicate_traced(
    kernel: &mut Kernel,
    pred: TermId,
    arg: TermId,
) -> Result<NormalizePredicate, String> {
    let instance = kernel.app(pred, &[arg]);
    let mut expansion = Expansion { calls: Vec::new() };
    let mut parents = Vec::new();

    let mut equation = if let Some(root) = build_redex_expansion(kernel, instance)? {
        let equation = root.result();
        for i in 0..root.calls.len() {
            parents.push(if i == 0 { vec![] } else { vec![Some(i - 1)] });
        }
        expansion.calls.extend(root.calls);
        equation
    } else {
        let refl = kernel
            .ax_eq_refl(instance)
            .map_err(|err| format!("ax_eq_refl: {err}"))?;
        expansion.push("ax_eq_refl", refl);
        parents.push(vec![]);
        refl
    };

    // The rewrite system has no fixed-point combinator, so it terminates for
    // well-sorted terms; the limit only protects against a malformed term.
    for _ in 0..10_000 {
        let current = equation_rhs(kernel, &equation)?;
        let Some((redex_path, subterm)) = find_redex_path(kernel, current, &mut Vec::new()) else {
            let normal = equation_rhs(kernel, &equation)?;
            return Ok((expansion, instance, normal, parents));
        };
        let Some(redex) = build_redex_expansion(kernel, subterm)? else {
            return Err(
                "internal error: found a redex but could not build its equation".to_owned(),
            );
        };
        let axiom = redex.result();
        let equation_node = expansion.calls.len() - 1;
        let start = expansion.calls.len();
        for i in 0..redex.calls.len() {
            parents.push(if i == 0 {
                vec![]
            } else {
                vec![Some(start + i - 1)]
            });
        }
        let redex_node = start + redex.calls.len() - 1;
        expansion.calls.extend(redex.calls);

        let mut path = Vec::with_capacity(redex_path.len() + 1);
        path.push(1); // the right-hand side of the equation
        path.extend(redex_path);
        equation = kernel
            .rewrite_at(&axiom, &equation, &path)
            .map_err(|err| format!("rewrite_at: {err}"))?;
        parents.push(vec![Some(redex_node), Some(equation_node)]);
        expansion.push("rewrite_at", equation);
    }

    Err("predicate normalization did not terminate".to_owned())
}

/// `unfold_pred(@thm, p, x)` replaces `p x` by its combinator normal form in
/// `@thm`, producing a proof of the rewritten proposition.
///
/// The equation `p x = normal` is produced by repeated `ax_*` / `rewrite_at`
/// steps; the final `rewrite` applies it to `@thm`.  All steps are primitive
/// kernel calls.
pub fn unfold_pred(
    kernel: &mut Kernel,
    target: &Thm,
    pred: TermId,
    arg: TermId,
) -> Result<Expansion, String> {
    Ok(unfold_pred_traced(kernel, target, pred, arg)?.0)
}

pub(crate) fn unfold_pred_traced(
    kernel: &mut Kernel,
    target: &Thm,
    pred: TermId,
    arg: TermId,
) -> Result<(Expansion, ExpansionParents), String> {
    let (mut expansion, instance, _normal, mut parents) =
        normalize_predicate_traced(kernel, pred, arg)?;
    let equation = expansion.result();
    let result = kernel.rewrite(&equation, target).map_err(|err| {
        format!(
            "rewrite: {err}\n  expected subterm: {}\n  theorem:          {}",
            display::pretty(kernel, instance),
            display::pretty(kernel, target.prop()),
        )
    })?;
    parents.push(vec![Some(expansion.calls.len() - 1), None]);
    expansion.push("rewrite", result);
    Ok((expansion, parents))
}

/// `fold_pred(@thm, p, x)` replaces the combinator normal form of `p x` by
/// `p x` in `@thm`, producing a proof of the rewritten proposition.
pub fn fold_pred(
    kernel: &mut Kernel,
    target: &Thm,
    pred: TermId,
    arg: TermId,
) -> Result<Expansion, String> {
    Ok(fold_pred_traced(kernel, target, pred, arg)?.0)
}

pub(crate) fn fold_pred_traced(
    kernel: &mut Kernel,
    target: &Thm,
    pred: TermId,
    arg: TermId,
) -> Result<(Expansion, ExpansionParents), String> {
    let (mut expansion, instance, normal, mut parents) =
        normalize_predicate_traced(kernel, pred, arg)?;
    let equation = expansion.result();
    let equation_node = expansion.calls.len() - 1;
    let sym = kernel
        .ax_eq_sym(instance, normal)
        .map_err(|err| format!("ax_eq_sym: {err}"))?;
    let sym_node = expansion.calls.len();
    parents.push(vec![]);
    expansion.push("ax_eq_sym", sym);
    let reversed = kernel
        .mp(&equation, &sym)
        .map_err(|err| format!("mp: {err}"))?;
    let reversed_node = expansion.calls.len();
    parents.push(vec![Some(equation_node), Some(sym_node)]);
    expansion.push("mp", reversed);
    let mut target_node = None;
    let result = match kernel.rewrite(&reversed, target) {
        Ok(result) => result,
        Err(original_error) => {
            // Import substitution can insert a lambda-generated combinator redex
            // into the *entire* target proposition. Normalize only in this
            // unambiguous case: do not rewrite unrelated parts of a larger
            // proposition or silently change the selected occurrence.
            let (normalized, normalized_parents) = normalize_traced(kernel, target)?;
            let normalized_target = normalized.result();
            if normalized_target.prop() != normal {
                return Err(format!(
                    "rewrite: {original_error}\n  expected normal form: {}\n  theorem:              {}\n  hint: the theorem must contain this normal form verbatim; run \
                     unfold_pred or normalize if it is still folded",
                    display::pretty(kernel, normal),
                    display::pretty(kernel, target.prop()),
                ));
            }
            let start = expansion.calls.len();
            parents.extend(
                normalized_parents
                    .into_iter()
                    .map(|ps| ps.into_iter().map(|p| p.map(|i| i + start)).collect()),
            );
            target_node = Some(start + normalized.calls.len() - 1);
            expansion.calls.extend(normalized.calls);
            kernel
                .rewrite(&reversed, &normalized_target)
                .map_err(|err| format!("rewrite: {err}"))?
        }
    };
    parents.push(vec![Some(reversed_node), target_node]);
    expansion.push("rewrite", result);
    Ok((expansion, parents))
}

/// `exists_intro(p, x, @p_x)` expands to the checked fold of `p x`,
/// `ax_ex_intro(p, x)` and `mp`.  For a Nat witness, `p` should include its
/// `natp` guard, e.g. `λx. natp(x) ∧ P(x)`.
pub fn exists_intro(
    kernel: &mut Kernel,
    pred: TermId,
    witness: TermId,
    proof: &Thm,
) -> Result<Expansion, String> {
    Ok(exists_intro_traced(kernel, pred, witness, proof)?.0)
}

pub(crate) fn exists_intro_traced(
    kernel: &mut Kernel,
    pred: TermId,
    witness: TermId,
    proof: &Thm,
) -> Result<(Expansion, ExpansionParents), String> {
    let (mut expansion, mut parents) = fold_pred_traced(kernel, proof, pred, witness)?;
    let folded_index = expansion.calls.len() - 1;
    let folded = expansion.result();
    let intro = kernel
        .ax_ex_intro(pred, witness)
        .map_err(|err| format!("ax_ex_intro: {err}"))?;
    let intro_index = expansion.calls.len();
    parents.push(vec![]);
    expansion.push("ax_ex_intro", intro);
    let result = kernel
        .mp(&folded, &intro)
        .map_err(|err| format!("mp: {err}"))?;
    parents.push(vec![Some(folded_index), Some(intro_index)]);
    expansion.push("mp", result);
    Ok((expansion, parents))
}

fn existential_predicate(kernel: &Kernel, exists: &Thm) -> Result<TermId, String> {
    let prop = exists.prop();
    if let Some((head, args)) = kernel.as_app(prop) {
        if kernel.atom_name(head) == "∃" && args.len() == 1 {
            return Ok(args[0]);
        }
    }
    Err(format!(
        "expected an existential theorem `∃p`, got {}",
        display::pretty(kernel, prop)
    ))
}

/// `assume_exists(@exists_p, x)` assumes the exact predicate instance carried
/// by `exists_p`, avoiding a second handwritten spelling of that term.
pub fn assume_exists(
    kernel: &mut Kernel,
    exists: &Thm,
    param: TermId,
) -> Result<Expansion, String> {
    let pred = existential_predicate(kernel, exists)?;
    let instance = kernel.app(pred, &[param]);
    let assumption = kernel
        .assume(instance)
        .map_err(|err| format!("assume: {err}"))?;
    let mut expansion = Expansion { calls: Vec::new() };
    expansion.push("assume", assumption);
    Ok(expansion)
}

/// `unfold_exists(@p_x, @exists_p, x)` unfolds the exact predicate instance
/// carried by `exists_p`, so callers do not need to recreate its RPN shape.
pub fn unfold_exists(
    kernel: &mut Kernel,
    target: &Thm,
    exists: &Thm,
    param: TermId,
) -> Result<Expansion, String> {
    let pred = existential_predicate(kernel, exists)?;
    unfold_pred(kernel, target, pred, param)
}

pub(crate) fn unfold_exists_traced(
    kernel: &mut Kernel,
    target: &Thm,
    exists: &Thm,
    param: TermId,
) -> Result<(Expansion, ExpansionParents), String> {
    let pred = existential_predicate(kernel, exists)?;
    unfold_pred_traced(kernel, target, pred, param)
}

/// `witness(@e, x)` keeps the folded instance in Γ but returns its unfolded body.
pub(crate) fn witness_traced(
    kernel: &mut Kernel,
    exists: &Thm,
    param: TermId,
) -> Result<(Expansion, ExpansionParents), String> {
    if kernel.as_atom(param).is_none() {
        return Err("witness: expected an atomic eigenparameter".to_owned());
    }
    let mut expansion = assume_exists(kernel, exists, param)?;
    let (body, local) = unfold_exists_traced(kernel, &expansion.result(), exists, param)?;
    let mut parents = vec![vec![]];
    parents.extend(local.into_iter().map(|row| {
        row.into_iter()
            .map(|p| Some(p.map_or(0, |i| i + 1)))
            .collect()
    }));
    expansion.calls.extend(body.calls);
    Ok((expansion, parents))
}

/// `finish_witness(@e, x, @body)` does not rely on any ambient witness stack.
pub fn finish_witness(
    kernel: &mut Kernel,
    exists: &Thm,
    param: TermId,
    body: &Thm,
) -> Result<Expansion, String> {
    let pred = existential_predicate(kernel, exists)?;
    let instance = kernel.app(pred, &[param]);
    let branch = kernel
        .deduct(body, instance)
        .map_err(|err| format!("deduct: {err}"))?;
    let result = kernel
        .ex_elim(pred, param, body.prop(), exists, &branch)
        .map_err(|err| format!("ex_elim: {err}"))?;
    let mut expansion = Expansion { calls: Vec::new() };
    expansion.push("deduct", branch);
    expansion.push("ex_elim", result);
    Ok(expansion)
}

/// `deduct_hyp(@proof, @hypothesis)` discharges the exact proposition carried
/// by a theorem produced with `assume`, without a second RPN spelling.
pub fn deduct_hyp(kernel: &mut Kernel, proof: &Thm, hypothesis: &Thm) -> Result<Expansion, String> {
    let result = kernel
        .deduct(proof, hypothesis.prop())
        .map_err(|err| format!("deduct: {err}"))?;
    let mut expansion = Expansion { calls: Vec::new() };
    expansion.push("deduct", result);
    Ok(expansion)
}

/// `ex_elim_infer(x, q, @exists_p, @p_x_imp_q)` reads the exact predicate from
/// `exists_p` and delegates all freshness checks to the primitive kernel rule.
pub fn ex_elim_infer(
    kernel: &mut Kernel,
    param: TermId,
    conclusion: TermId,
    exists: &Thm,
    body: &Thm,
) -> Result<Expansion, String> {
    let pred = existential_predicate(kernel, exists)?;
    let result = kernel
        .ex_elim(pred, param, conclusion, exists, body)
        .map_err(|err| format!("ex_elim: {err}"))?;
    let mut expansion = Expansion { calls: Vec::new() };
    expansion.push("ex_elim", result);
    Ok(expansion)
}

/// Returns the predicate of a universal theorem `⊢ ∀p`.
fn forall_predicate(kernel: &Kernel, prop: TermId) -> Result<TermId, String> {
    if let Some((head, args)) = kernel.as_app(prop) {
        if kernel.atom_name(head) == "∀" && args.len() == 1 {
            return Ok(args[0]);
        }
    }
    Err(format!(
        "expected a universal theorem `∀ p`, got {}",
        display::pretty(kernel, prop)
    ))
}

/// `normalize(@thm)` contracts every combinator redex in the theorem's
/// proposition.
///
/// Unlike [`unfold_pred`] it needs no predicate and argument: it walks the
/// whole proposition and replaces every `I` / `K` / `B` / `C` / `S` / `Φ`
/// prefix by its defining equation, one primitive `rewrite_at` per redex.  A
/// proposition without a redex is returned unchanged through a reflexive
/// rewrite, so the macro always yields at least one checked step.
pub fn normalize(kernel: &mut Kernel, target: &Thm) -> Result<Expansion, String> {
    Ok(normalize_traced(kernel, target)?.0)
}

/// Primitive parents: None denotes the external target, Some(i) a local call.
pub(crate) fn normalize_traced(
    kernel: &mut Kernel,
    target: &Thm,
) -> Result<(Expansion, ExpansionParents), String> {
    let mut expansion = Expansion { calls: Vec::new() };
    let mut parents = Vec::new();
    let mut current_node = None;
    let mut current = *target;
    let mut rounds = 0usize;

    loop {
        if rounds >= 10_000 {
            return Err("normalization did not terminate".to_owned());
        }
        let Some((path, subterm)) = find_redex_path(kernel, current.prop(), &mut Vec::new()) else {
            break;
        };
        let Some(redex) = build_redex_expansion(kernel, subterm)? else {
            return Err(
                "internal error: found a redex but could not build its equation".to_owned(),
            );
        };
        let equation = redex.result();
        let redex_start = expansion.calls.len();
        for index in 0..redex.calls.len() {
            parents.push(if index == 0 {
                vec![]
            } else {
                vec![Some(redex_start + index - 1)]
            });
        }
        let redex_node = redex_start + redex.calls.len() - 1;
        expansion.calls.extend(redex.calls);
        current = kernel
            .rewrite_at(&equation, &current, &path)
            .map_err(|err| format!("rewrite_at: {err}"))?;
        parents.push(vec![Some(redex_node), current_node]);
        current_node = Some(expansion.calls.len());
        expansion.push("rewrite_at", current);
        rounds += 1;
    }

    if expansion.calls.is_empty() {
        let refl = kernel
            .ax_eq_refl(current.prop())
            .map_err(|err| format!("ax_eq_refl: {err}"))?;
        expansion.push("ax_eq_refl", refl);
        parents.push(vec![]);
        let unchanged = kernel
            .rewrite(&refl, &current)
            .map_err(|err| format!("rewrite: {err}"))?;
        expansion.push("rewrite", unchanged);
        parents.push(vec![Some(0), None]);
    }
    Ok((expansion, parents))
}

/// Returns the combinator normal form of `pred arg`.
///
/// This is the term the proof-producing normalizer proves `pred arg` equal to.
/// The `check` directive uses it to compare two predicates by their behaviour
/// at a fresh parameter instead of by their point-free syntax.
pub fn normal_form(kernel: &mut Kernel, pred: TermId, arg: TermId) -> Result<TermId, String> {
    let (_expansion, _instance, normal) = normalize_predicate(kernel, pred, arg)?;
    Ok(normal)
}

/// `generalize(x, @thm)` closes a derivation over the parameter `x`.
///
/// The induction/universal predicate is *inferred* by bracket abstraction:
/// `p = [x] thm.prop()`.  The macro proves `p x = thm.prop()` by contracting
/// `p x` along a shortest sequence of redexes, folds the theorem back to
/// `p x` and applies the primitive `forall_intro` rule.  Callers therefore
/// never spell out the point-free predicate; it is determined by the theorem
/// they already have.
///
/// Keep predicate applications *folded* (`natp x → (p x → p (succ x))`)
/// rather than fully normalized.  Normalizing inlines the argument into the
/// body, and abstraction cannot invert that substitution, so the inferred
/// predicate would be the substituted family instead of `p`.  This is exactly
/// what makes the induction step infer `Φ(→, natp, Φ(→, p, B p succ))`.
pub fn generalize(kernel: &mut Kernel, thm: &Thm, param: TermId) -> Result<Expansion, String> {
    Ok(generalize_traced(kernel, thm, param)?.0)
}

pub(crate) fn generalize_traced(
    kernel: &mut Kernel,
    thm: &Thm,
    param: TermId,
) -> Result<(Expansion, ExpansionParents), String> {
    if kernel.as_atom(param).is_none() {
        return Err(format!(
            "generalize: the generalized argument {} is not an atom",
            display::pretty(kernel, param)
        ));
    }
    let body = thm.prop();
    let pred = crate::bracket::abstract_over(kernel, param, body)
        .map_err(|err| format!("generalize: {err}"))?;
    let instance = kernel.app(pred, &[param]);
    let chain = reduction_chain(kernel, instance, body)?;

    let mut expansion = Expansion { calls: Vec::new() };
    let mut parents = vec![vec![]];
    let mut equation = kernel
        .ax_eq_refl(instance)
        .map_err(|err| format!("ax_eq_refl: {err}"))?;
    expansion.push("ax_eq_refl", equation);
    for path in chain {
        let current = equation_rhs(kernel, &equation)?;
        let subterm = term_at_path(kernel, current, &path).ok_or_else(|| {
            format!(
                "generalize: internal error: no subterm at path {}",
                path_to_string(&path)
            )
        })?;
        let redex = build_redex_expansion(kernel, subterm)?
            .ok_or_else(|| "generalize: internal error: lost a redex".to_owned())?;
        let axiom = redex.result();
        let prior = expansion.calls.len() - 1;
        let start = expansion.calls.len();
        for i in 0..redex.calls.len() {
            parents.push(if i == 0 {
                vec![]
            } else {
                vec![Some(start + i - 1)]
            });
        }
        let redex_node = start + redex.calls.len() - 1;
        expansion.calls.extend(redex.calls);
        let mut full = Vec::with_capacity(path.len() + 1);
        full.push(1); // the right-hand side of `instance = current`
        full.extend(path.iter().copied());
        equation = kernel
            .rewrite_at(&axiom, &equation, &full)
            .map_err(|err| format!("rewrite_at: {err}"))?;
        parents.push(vec![Some(redex_node), Some(prior)]);
        expansion.push("rewrite_at", equation);
    }

    let equation_node = expansion.calls.len() - 1;
    let sym = kernel
        .ax_eq_sym(instance, body)
        .map_err(|err| format!("ax_eq_sym: {err}"))?;
    let sym_node = expansion.calls.len();
    parents.push(vec![]);
    expansion.push("ax_eq_sym", sym);
    let reversed = kernel
        .mp(&equation, &sym)
        .map_err(|err| format!("mp: {err}"))?;
    let reversed_node = expansion.calls.len();
    parents.push(vec![Some(equation_node), Some(sym_node)]);
    expansion.push("mp", reversed);
    let folded = kernel
        .rewrite(&reversed, thm)
        .map_err(|err| format!("rewrite: {err}"))?;
    let folded_node = expansion.calls.len();
    parents.push(vec![Some(reversed_node), None]);
    expansion.push("rewrite", folded);
    let result = kernel
        .forall_intro(pred, param, &folded)
        .map_err(|err| format!("forall_intro: {err}"))?;
    parents.push(vec![Some(folded_node)]);
    expansion.push("forall_intro", result);
    Ok((expansion, parents))
}

/// `generalize_as(p, x, @p_x)` closes an explicit predicate without asking the
/// reducer to infer it from a large theorem. It expands to `fold_pred` followed
/// by the primitive `forall_intro`; all kernel freshness/sort checks remain.
pub fn generalize_as(
    kernel: &mut Kernel,
    pred: TermId,
    param: TermId,
    thm: &Thm,
) -> Result<Expansion, String> {
    Ok(generalize_as_traced(kernel, pred, param, thm)?.0)
}

pub(crate) fn generalize_as_traced(
    kernel: &mut Kernel,
    pred: TermId,
    param: TermId,
    thm: &Thm,
) -> Result<(Expansion, ExpansionParents), String> {
    let (mut expansion, mut parents) = fold_pred_traced(kernel, thm, pred, param)?;
    let folded_index = expansion.calls.len() - 1;
    let folded = expansion.result();
    let result = kernel
        .forall_intro(pred, param, &folded)
        .map_err(|err| format!("forall_intro: {err}"))?;
    parents.push(vec![Some(folded_index)]);
    expansion.push("forall_intro", result);
    Ok((expansion, parents))
}

/// Returns every redex path in `term`, root-first.
fn collect_redex_paths(
    kernel: &Kernel,
    term: TermId,
    path: &mut Vec<u32>,
    out: &mut Vec<Vec<u32>>,
) {
    if as_prefix_redex(kernel, term).is_some() {
        out.push(path.clone());
    }
    if let Some((_, args)) = kernel.as_app(term) {
        for (index, arg) in args.iter().enumerate() {
            path.push(index as u32);
            collect_redex_paths(kernel, *arg, path, out);
            path.pop();
        }
    }
}

fn term_at_path(kernel: &Kernel, term: TermId, path: &[u32]) -> Option<TermId> {
    let mut current = term;
    for &index in path {
        let (_, args) = kernel.as_app(current)?;
        current = *args.get(index as usize)?;
    }
    Some(current)
}

/// Rebuilds `term` with the subterm at `path` replaced by `replacement`.
fn replace_at(
    kernel: &mut Kernel,
    term: TermId,
    path: &[u32],
    replacement: TermId,
) -> Option<TermId> {
    if path.is_empty() {
        return Some(replacement);
    }
    let (head, args) = kernel.as_app(term)?;
    let index = path[0] as usize;
    if index >= args.len() {
        return None;
    }
    let mut new_args = args.to_vec();
    let child = replace_at(kernel, new_args[index], &path[1..], replacement)?;
    new_args[index] = child;
    let head_term = kernel.atom_term(head);
    Some(kernel.app(head_term, &new_args))
}

fn path_to_string(path: &[u32]) -> String {
    let parts: Vec<String> = path.iter().map(|index| index.to_string()).collect();
    format!("({})", parts.join(" "))
}

const REDUCTION_NODE_CAP: usize = 4096;
const REDUCTION_DEPTH_CAP: usize = 64;

/// Finds a shortest sequence of single redex contractions taking `start` to
/// `target`, returned as the redex paths (each relative to the term reached by
/// the previous step).
///
/// `generalize` needs the equation `p x = body`, not the full normal form of
/// `p x`: the body may itself contain redexes (`p` applied to a non-variable
/// argument, as in an induction step) that must be left alone.  Breadth-first
/// search over the small contraction graph finds the shortest such path; the
/// caps keep a pathological term from exploding the search.
fn reduction_chain(
    kernel: &mut Kernel,
    start: TermId,
    target: TermId,
) -> Result<Vec<Vec<u32>>, String> {
    if start == target {
        return Ok(Vec::new());
    }

    let mut queue = VecDeque::new();
    let mut parent: HashMap<TermId, (TermId, Vec<u32>)> = HashMap::new();
    let mut depth: HashMap<TermId, usize> = HashMap::new();
    queue.push_back(start);
    depth.insert(start, 0);

    while let Some(current) = queue.pop_front() {
        let current_depth = depth[&current];
        if current_depth >= REDUCTION_DEPTH_CAP || depth.len() >= REDUCTION_NODE_CAP {
            continue;
        }
        let mut paths = Vec::new();
        collect_redex_paths(kernel, current, &mut Vec::new(), &mut paths);
        for path in paths {
            let Some(subterm) = term_at_path(kernel, current, &path) else {
                continue;
            };
            let Some(redex) = build_redex_expansion(kernel, subterm)? else {
                continue;
            };
            let Some(contractum) = equation_rhs(kernel, &redex.result()).ok() else {
                continue;
            };
            let Some(next) = replace_at(kernel, current, &path, contractum) else {
                continue;
            };
            if next == start || parent.contains_key(&next) {
                continue;
            }
            parent.insert(next, (current, path.clone()));
            depth.insert(next, current_depth + 1);
            if next == target {
                let mut chain = vec![path];
                let mut node = current;
                while let Some((previous, step)) = parent.get(&node) {
                    chain.push(step.clone());
                    node = *previous;
                }
                chain.reverse();
                return Ok(chain);
            }
            queue.push_back(next);
        }
    }

    Err(format!(
        "generalize: could not express the theorem as `p x`\n  \
         theorem: {}\n  \
         hint: keep the predicate applications folded (do not normalize before generalizing)",
        display::pretty(kernel, target),
    ))
}

/// `inst(@forall_p, x)` instantiates a universal theorem and normalizes the
/// result.
///
/// The predicate is read off the theorem's `∀ p` conclusion, so the caller
/// does not repeat it; the instance `p x` is then put in combinator normal
/// form, which is the readable shape the arithmetic lemmas use.
pub fn inst(kernel: &mut Kernel, univ: &Thm, x: TermId) -> Result<Expansion, String> {
    Ok(inst_traced(kernel, univ, x)?.0)
}

pub(crate) fn inst_traced(
    kernel: &mut Kernel,
    univ: &Thm,
    x: TermId,
) -> Result<(Expansion, ExpansionParents), String> {
    let pred = forall_predicate(kernel, univ.prop())?;
    let mut expansion =
        instantiate_mp(kernel, univ, pred, x).map_err(|err| format!("instantiate_mp: {err}"))?;
    let instance = expansion.result();
    let (unfolded, unfolded_parents) = unfold_pred_traced(kernel, &instance, pred, x)?;
    let start = expansion.calls.len();
    let mut parents = vec![vec![], vec![None, Some(0)]];
    parents.extend(unfolded_parents.into_iter().map(|ps| {
        ps.into_iter()
            .map(|p| Some(p.map(|i| start + i).unwrap_or(start - 1)))
            .collect()
    }));
    expansion.calls.extend(unfolded.calls);
    Ok((expansion, parents))
}

/// `exfalso(@false, P)` expands to `ax_false_elim(P); mp`.
pub fn exfalso(
    kernel: &mut Kernel,
    falsity: &Thm,
    proposition: TermId,
) -> Result<Expansion, Error> {
    let elimination = kernel.ax_false_elim(proposition)?;
    let result = kernel.mp(falsity, &elimination)?;
    let mut expansion = Expansion { calls: Vec::new() };
    expansion.push("ax_false_elim", elimination);
    expansion.push("mp", result);
    Ok(expansion)
}

/// `deduct2(@thm, H1, H2)` discharges H1, then H2, using two `deduct` calls.
pub fn deduct2(
    kernel: &mut Kernel,
    theorem: &Thm,
    first: TermId,
    second: TermId,
) -> Result<Expansion, Error> {
    let once = kernel.deduct(theorem, first)?;
    let result = kernel.deduct(&once, second)?;
    let mut expansion = Expansion { calls: Vec::new() };
    expansion.push("deduct", once);
    expansion.push("deduct", result);
    Ok(expansion)
}

/// `deduct_mp(@premise, @implication, H)` expands to `mp; deduct`.
pub fn deduct_mp(
    kernel: &mut Kernel,
    premise: &Thm,
    implication: &Thm,
    hypothesis: TermId,
) -> Result<Expansion, Error> {
    let applied = kernel.mp(premise, implication)?;
    let result = kernel.deduct(&applied, hypothesis)?;
    let mut expansion = Expansion { calls: Vec::new() };
    expansion.push("mp", applied);
    expansion.push("deduct", result);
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
    fn inst_matches_instantiate_mp_plus_unfold_pred() {
        let mut k = Kernel::new();
        let x = k.atom("x");
        let p = k.plus_zero_pred();
        let univ = k.ax_plus_0().expect("plus_0");

        let manual = {
            let mut expansion = Expansion { calls: Vec::new() };
            let inst_axiom = k.ax_forall_inst(p, x).expect("ax_forall_inst");
            expansion.push("ax_forall_inst", inst_axiom);
            let at_x = k.mp(&univ, &inst_axiom).expect("mp");
            expansion.push("mp", at_x);
            let unfolded = unfold_pred(&mut k, &at_x, p, x).expect("unfold_pred");
            expansion.calls.extend(unfolded.calls);
            expansion
        };
        let via = inst(&mut k, &univ, x).expect("inst macro");

        assert_eq!(via.result().prop(), manual.result().prop());
        let manual_rules: Vec<_> = manual.calls.iter().map(|call| call.rule).collect();
        let via_rules: Vec<_> = via.calls.iter().map(|call| call.rule).collect();
        assert_eq!(via_rules, manual_rules);
    }

    #[test]
    fn inst_rejects_a_non_universal_theorem() {
        let mut k = Kernel::new();
        let c = k.consts();
        let refl = k.ax_eq_refl(c.zero).expect("0 = 0");
        let err = inst(&mut k, &refl, c.zero).unwrap_err();
        assert!(err.contains("universal theorem"), "{err}");
    }

    #[test]
    fn normalize_matches_unfold_pred() {
        let mut k = Kernel::new();
        let x = k.atom("x");
        let p = k.plus_zero_pred();
        let univ = k.ax_plus_0().expect("plus_0");
        let inst_ax = k.ax_forall_inst(p, x).expect("ax_forall_inst");
        let at_x = k.mp(&univ, &inst_ax).expect("mp");

        let manual = unfold_pred(&mut k, &at_x, p, x).expect("unfold_pred");
        let via = normalize(&mut k, &at_x).expect("normalize");
        assert_eq!(via.result().prop(), manual.result().prop());
    }

    #[test]
    fn normalize_matches_two_unfold_pred_calls() {
        let mut k = Kernel::new();
        let c = k.consts();
        let x = k.atom("x");
        let p = k.plus_zero_pred();

        // body = natp x → (p x → p (succ x)), as an open derivation.
        let px = k.app(p, &[x]);
        let succ_x = k.app(c.succ, &[x]);
        let p_succ_x = k.app(p, &[succ_x]);
        let natp_x = k.app(c.natp, &[x]);
        let inner = k.app(c.imp, &[px, p_succ_x]);
        let body = k.app(c.imp, &[natp_x, inner]);
        let open = k.assume(body).expect("assume");

        let manual = {
            let first = unfold_pred(&mut k, &open, p, x).expect("unfold p x");
            unfold_pred(&mut k, &first.result(), p, succ_x).expect("unfold p (succ x)")
        };
        let via = normalize(&mut k, &open).expect("normalize");

        assert_eq!(via.result().prop(), manual.result().prop());
        assert_eq!(
            k.hypotheses(&via.result()).expect("hypotheses"),
            k.hypotheses(&open).expect("hypotheses")
        );
    }

    #[test]
    fn normalize_is_a_no_op_without_redexes() {
        let mut k = Kernel::new();
        let natp_zero = k.ax_natp_0().expect("natp 0");
        let via = normalize(&mut k, &natp_zero).expect("normalize");
        assert_eq!(via.result().prop(), natp_zero.prop());
        assert!(via.result().is_closed());
    }

    #[test]
    fn generalize_infers_the_induction_step_predicate() {
        let mut k = Kernel::new();
        let c = k.consts();
        let x = k.atom("x");
        let p = k.plus_zero_pred();

        // body = natp x → (p x → p (succ x)), with `p x` left folded.
        let px = k.app(p, &[x]);
        let succ_x = k.app(c.succ, &[x]);
        let p_succ_x = k.app(p, &[succ_x]);
        let natp_x = k.app(c.natp, &[x]);
        let inner = k.app(c.imp, &[px, p_succ_x]);
        let body = k.app(c.imp, &[natp_x, inner]);

        // The abstraction must reproduce the kernel's induction-step shape
        // `Φ(→, natp, Φ(→, p, B p succ))`.
        let inferred = crate::bracket::abstract_over(&mut k, x, body).expect("abstract");
        let succ_case = k.app(c.comb_b, &[p, c.succ]);
        let step_body = k.app(c.comb_phi, &[c.imp, p, succ_case]);
        let expected = k.app(c.comb_phi, &[c.imp, c.natp, step_body]);
        assert_eq!(inferred, expected);

        // And `p x` must reduce to the body, so `generalize` can fold it.
        let start = k.app(inferred, &[x]);
        let chain = reduction_chain(&mut k, start, body).expect("reduction chain");
        assert!(!chain.is_empty());
    }

    #[test]
    fn generalize_closes_a_parameter_and_matches_fold_plus_forall() {
        let mut k = Kernel::new();
        let x = k.atom("x");
        // Pin x to the PA domain before both abstractions.  The Z0 kernel
        // constrains generalized parameters to the individual domain, so a
        // later `forall_intro` can make the abstracted parameter's sort known;
        // both comparisons below must observe the same query state.
        let natp_x = k.app(k.consts().natp, &[x]);
        k.ensure_prop(natp_x).expect("pin x : Nat");
        let body = k.ax_eq_refl(x).expect("x = x"); // closed, normal form
        let pred = crate::bracket::abstract_over(&mut k, x, body.prop()).expect("abstract");

        let manual = {
            let folded = fold_pred(&mut k, &body, pred, x).expect("fold_pred");
            k.forall_intro(pred, x, &folded.result())
                .expect("forall_intro")
        };
        let via = generalize(&mut k, &body, x).expect("generalize");
        assert_eq!(via.result().prop(), manual.prop());
        let forall = k.app(k.consts().forall, &[pred]);
        assert_eq!(via.result().prop(), forall);
        // The expansion is a primitive trace: a reflexive equation, one
        // `rewrite_at` per contraction, then symmetry, MP, fold and ∀-intro.
        let rules: Vec<&str> = via.calls.iter().map(|call| call.rule).collect();
        assert_eq!(rules.first().copied(), Some("ax_eq_refl"));
        assert_eq!(
            &rules[rules.len() - 4..],
            &["ax_eq_sym", "mp", "rewrite", "forall_intro"]
        );
    }

    #[test]
    fn iff_intro_matches_the_expanded_proof() {
        let mut k = Kernel::new();
        let c = k.consts();
        let p = natp(&mut k, c.zero);

        let refl = k.ax_eq_refl(p).expect("p = p");
        let left = k.ax_iff_left(p, p).expect("iff left");
        let right = k.ax_iff_right(p, p).expect("iff right");
        let forward = k.mp(&refl, &left).expect("p → p");
        let backward = k.mp(&refl, &right).expect("p → p");
        assert_eq!(forward.prop(), backward.prop());

        let expanded = {
            let axiom = k.ax_iff_intro(p, p).expect("iff intro");
            let after_forward = k.mp(&forward, &axiom).expect("(p → p) → p = p");
            k.mp(&backward, &after_forward).expect("p = p")
        };
        let via_macro = iff_intro(&mut k, &forward, &backward).expect("macro");
        assert_eq!(via_macro.calls.len(), 3);
        assert_eq!(via_macro.calls[0].rule, "ax_iff_intro");
        assert_eq!(via_macro.calls[1].rule, "mp");
        assert_eq!(via_macro.calls[2].rule, "mp");
        assert_eq!(via_macro.result().prop(), expanded.prop());
    }

    #[test]
    fn iff_intro_rejects_a_non_implication() {
        let mut k = Kernel::new();
        let c = k.consts();
        let refl = k.ax_eq_refl(c.zero).expect("0 = 0");
        let err = iff_intro(&mut k, &refl, &refl).unwrap_err();
        assert!(err.contains("expected an implication"), "{err}");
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
    fn unfold_pred_normalizes_a_point_free_predicate() {
        let mut k = Kernel::new();
        let c = k.consts();
        let x = k.atom("x");
        let p = k.zero_plus_pred();
        let instance = k.app(p, &[x]);
        let normal = {
            let sum = k.app(c.plus, &[c.zero, x]);
            k.app(c.eq, &[sum, x])
        };

        // The target is `p x = p x`; unfolding replaces the first occurrence
        // (the left-hand side) by the normal form.
        let refl = k.ax_eq_refl(instance).expect("p x = p x");
        let expansion = unfold_pred(&mut k, &refl, p, x).expect("unfold_pred");
        assert_eq!(expansion.result().prop(), k.app(c.eq, &[normal, instance]));

        // On an open derivation whose proposition is exactly `p x`, the
        // result is the normal form.
        let open = k.assume(instance).expect("assume p x");
        let expansion = unfold_pred(&mut k, &open, p, x).expect("unfold_pred on open");
        assert_eq!(expansion.result().prop(), normal);
        assert_eq!(
            k.hypotheses(&expansion.result()).expect("hypotheses"),
            &[instance][..]
        );
    }

    #[test]
    fn fold_pred_folds_the_normal_form_back() {
        let mut k = Kernel::new();
        let c = k.consts();
        let x = k.atom("x");
        let p = k.zero_plus_pred();
        let instance = k.app(p, &[x]);
        let normal = {
            let sum = k.app(c.plus, &[c.zero, x]);
            k.app(c.eq, &[sum, x])
        };

        let refl = k.ax_eq_refl(normal).expect("normal = normal");
        let expansion = fold_pred(&mut k, &refl, p, x).expect("fold_pred");
        assert_eq!(expansion.result().prop(), k.app(c.eq, &[instance, normal]));

        let open = k.assume(normal).expect("assume normal");
        let expansion = fold_pred(&mut k, &open, p, x).expect("fold_pred on open");
        assert_eq!(expansion.result().prop(), instance);
    }

    #[test]
    fn fold_pred_normalizes_whole_target_without_losing_hypotheses() {
        let mut k = Kernel::new();
        let c = k.consts();
        let normal = k.app(c.natp, &[c.zero]);
        let identity_natp = k.app(c.comb_i, &[c.natp]);
        let redex = k.app(identity_natp, &[c.zero]);
        let target = k.assume(redex).unwrap();
        let expansion = fold_pred(&mut k, &target, c.natp, c.zero).unwrap();
        assert_eq!(expansion.result().prop(), normal);
        assert_eq!(k.hypotheses(&expansion.result()).unwrap(), &[redex]);
        assert!(expansion.calls.iter().any(|call| call.rule == "rewrite_at"));
        assert_eq!(expansion.calls.last().unwrap().rule, "rewrite");

        // A different proposition is not accepted merely because normalization
        // was attempted; matching the whole normal form is mandatory.
        let other = k.app(c.comb_i, &[c.falsity]);
        let other_target = k.assume(other).unwrap();
        assert!(fold_pred(&mut k, &other_target, c.natp, c.zero).is_err());
    }

    #[test]
    fn unfold_pred_handles_c_and_i_redexes() {
        // The base `P0 0` chain of the plus-zero axiom needs Φ, C and I.
        let mut k = Kernel::new();
        let c = k.consts();
        let p0 = k.plus_zero_pred();
        let instance = k.app(p0, &[c.zero]);

        let natp0 = k.app(c.natp, &[c.zero]);
        let zero_plus_zero = {
            let sum = k.app(c.plus, &[c.zero, c.zero]);
            k.app(c.eq, &[sum, c.zero])
        };
        let normal = k.app(c.imp, &[natp0, zero_plus_zero]);

        let refl = k.ax_eq_refl(instance).expect("P0 0 = P0 0");
        let expansion = unfold_pred(&mut k, &refl, p0, c.zero).expect("unfold_pred");
        assert_eq!(expansion.result().prop(), k.app(c.eq, &[normal, instance]));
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
