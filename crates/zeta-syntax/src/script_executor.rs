//! Applies one typed script call through the trusted kernel.

use std::collections::HashMap;

use zeta_core::{Kernel, TermId, Theory, Thm};

use crate::macros;
use crate::rules::{axiom_arity, rule_allowed_in, rule_required_theory, theory_name};
use crate::script_ast::{Call, SpecializeArg};
use crate::term_text::{self, AtomScope, TermExpr};

/// A traced macro may reference more than one external theorem.
pub(super) enum Parent {
    Local(usize),
    Input,
    Named(String),
}

pub(super) struct StepExecution {
    pub(super) parts: Vec<(String, Thm)>,
    pub(super) parents: Option<Vec<Vec<Parent>>>,
}

pub(super) fn run_step(
    kernel: &mut Kernel,
    theory: Theory,
    term_env: &HashMap<String, TermId>,
    scope: &mut AtomScope,
    thm_env: &HashMap<String, Thm>,
    call: &Call,
) -> Result<StepExecution, String> {
    let rule = call.rule_name();
    if !rule_allowed_in(rule, theory) {
        let required = rule_required_theory(rule).unwrap_or("a different theory");
        return Err(format!(
            "rule `{rule}` is not allowed: required theory {required}, actual theory {}",
            theory_name(theory)
        ));
    }
    if let Call::Specialize { thm, args } = call {
        let mut current = *lookup_thm(thm_env, thm)?;
        let mut parts = Vec::new();
        let mut parents = Vec::new();
        if args.is_empty() {
            return Err("specialize: missing argument".to_owned());
        }
        for (index, arg) in args.iter().enumerate() {
            let at = |err: String| format!("specialize argument {}: {err}", index + 2);
            let base = parts.len();
            let previous = || base.checked_sub(1).map_or(Parent::Input, Parent::Local);
            match arg {
                SpecializeArg::Term(expr) => {
                    // Intern in application order: preceding inst/mp may constrain sorts.
                    let x = intern_term(kernel, term_env, scope, expr).map_err(at)?;
                    let (expansion, local) =
                        macros::inst_traced(kernel, &current, x).map_err(at)?;
                    current = expansion.result();
                    parts.extend(expansion_steps(expansion));
                    parents.extend(local.into_iter().map(|row| {
                        row.into_iter()
                            .map(|p| p.map_or_else(previous, |i| Parent::Local(base + i)))
                            .collect()
                    }));
                }
                SpecializeArg::Proof(name) => {
                    let premise = lookup_thm(thm_env, name).map_err(at)?;
                    current = kernel
                        .mp(premise, &current)
                        .map_err(|err| at(format!("mp: {err}")))?;
                    parts.push(("mp".to_owned(), current));
                    parents.push(vec![Parent::Named(name.clone()), previous()]);
                }
            }
        }
        return Ok(StepExecution {
            parts,
            parents: Some(parents),
        });
    }
    if let Some(result) = run_traced_macro(kernel, term_env, scope, thm_env, call) {
        return result;
    }
    run_plain_step(kernel, term_env, scope, thm_env, call).map(|parts| StepExecution {
        parts,
        parents: None,
    })
}

fn run_traced_macro(
    kernel: &mut Kernel,
    term_env: &HashMap<String, TermId>,
    scope: &mut AtomScope,
    thm_env: &HashMap<String, Thm>,
    call: &Call,
) -> Option<Result<StepExecution, String>> {
    let result = match call {
        Call::Witness { exists, param } => (|| {
            let exists = lookup_thm(thm_env, exists)?;
            let param = intern_term(kernel, term_env, scope, param)?;
            macros::witness_traced(kernel, exists, param)
        })(),
        Call::NormalizeTermEq { term } => (|| {
            let term = intern_term(kernel, term_env, scope, term)?;
            let (expansion, parents) = macros::normalize_term_eq_traced(kernel, term, 10_000)?;
            let parents = parents
                .into_iter()
                .map(|step| step.into_iter().map(Some).collect())
                .collect();
            Ok((expansion, parents))
        })(),
        Call::Normalize { target } => (|| {
            let target = lookup_thm(thm_env, target)?;
            macros::normalize_traced(kernel, target)
        })(),
        Call::ExistsIntro {
            pred,
            witness,
            proof,
        } => (|| {
            let proof = lookup_thm(thm_env, proof)?;
            let pred = intern_term(kernel, term_env, scope, pred)?;
            let witness = intern_term(kernel, term_env, scope, witness)?;
            macros::exists_intro_traced(kernel, pred, witness, proof)
        })(),
        Call::UnfoldExists {
            target,
            exists,
            param,
        } => (|| {
            let target = lookup_thm(thm_env, target)?;
            let exists = lookup_thm(thm_env, exists)?;
            let param = intern_term(kernel, term_env, scope, param)?;
            macros::unfold_exists_traced(kernel, target, exists, param)
        })(),
        Call::FoldPred { target, pred, arg } => (|| {
            let target = lookup_thm(thm_env, target)?;
            let pred = intern_term(kernel, term_env, scope, pred)?;
            let arg = intern_term(kernel, term_env, scope, arg)?;
            macros::fold_pred_traced(kernel, target, pred, arg)
        })(),
        Call::UnfoldPred { target, pred, arg } => (|| {
            let target = lookup_thm(thm_env, target)?;
            let pred = intern_term(kernel, term_env, scope, pred)?;
            let arg = intern_term(kernel, term_env, scope, arg)?;
            macros::unfold_pred_traced(kernel, target, pred, arg)
        })(),
        Call::Inst { univ, x } => (|| {
            let univ = lookup_thm(thm_env, univ)?;
            let x = intern_term(kernel, term_env, scope, x)?;
            macros::inst_traced(kernel, univ, x)
        })(),
        Call::GeneralizeAs { pred, param, thm } => (|| {
            let thm = lookup_thm(thm_env, thm)?;
            let pred = intern_term(kernel, term_env, scope, pred)?;
            let param = intern_term(kernel, term_env, scope, param)?;
            macros::generalize_as_traced(kernel, pred, param, thm)
        })(),
        Call::Generalize { param, thm } => (|| {
            let thm = lookup_thm(thm_env, thm)?;
            let param = intern_term(kernel, term_env, scope, param)?;
            macros::generalize_traced(kernel, thm, param)
        })(),
        _ => return None,
    };
    Some(result.map(|(expansion, parents)| {
        StepExecution {
            parts: expansion_steps(expansion),
            parents: Some(
                parents
                    .into_iter()
                    .map(|row| {
                        row.into_iter()
                            .map(|p| p.map_or(Parent::Input, Parent::Local))
                            .collect()
                    })
                    .collect(),
            ),
        }
    }))
}

fn run_plain_step(
    kernel: &mut Kernel,
    term_env: &HashMap<String, TermId>,
    scope: &mut AtomScope,
    thm_env: &HashMap<String, Thm>,
    call: &Call,
) -> Result<Vec<(String, Thm)>, String> {
    match call {
        Call::Mp { ante, imp } => {
            let antecedent = lookup_thm(thm_env, ante)?;
            let implication = lookup_thm(thm_env, imp)?;
            let thm = kernel
                .mp(antecedent, implication)
                .map_err(|err| format!("mp: {err}"))?;
            Ok(vec![("mp".to_owned(), thm)])
        }
        Call::Congr { eq, arg } => {
            let equation = lookup_thm(thm_env, eq)?;
            let arg = intern_term(kernel, term_env, scope, arg)?;
            let thm = kernel
                .congr(equation, arg)
                .map_err(|err| format!("congr: {err}"))?;
            Ok(vec![("congr".to_owned(), thm)])
        }
        Call::CongrFun { eq, function } => {
            let equation = lookup_thm(thm_env, eq)?;
            let function = intern_term(kernel, term_env, scope, function)?;
            let thm = kernel
                .congr_fun(equation, function)
                .map_err(|err| format!("congr_fun: {err}"))?;
            Ok(vec![("congr_fun".to_owned(), thm)])
        }
        Call::Rewrite { eq, target } => {
            let equation = lookup_thm(thm_env, eq)?;
            let target = lookup_thm(thm_env, target)?;
            let thm = kernel
                .rewrite(equation, target)
                .map_err(|err| format!("rewrite: {err}"))?;
            Ok(vec![("rewrite".to_owned(), thm)])
        }
        Call::RewriteAt { eq, target, path } => {
            let equation = lookup_thm(thm_env, eq)?;
            let target = lookup_thm(thm_env, target)?;
            let thm = kernel
                .rewrite_at(equation, target, path)
                .map_err(|err| format!("rewrite_at: {err}"))?;
            Ok(vec![("rewrite_at".to_owned(), thm)])
        }
        Call::ForallIntro { thm, pred, param } => {
            let proof = lookup_thm(thm_env, thm)?;
            let pred = intern_term(kernel, term_env, scope, pred)?;
            let param = intern_term(kernel, term_env, scope, param)?;
            let result = kernel
                .forall_intro(pred, param, proof)
                .map_err(|err| format!("forall_intro: {err}"))?;
            Ok(vec![("forall_intro".to_owned(), result)])
        }
        Call::ExElim {
            pred,
            param,
            conclusion,
            exists,
            body,
        } => {
            let pred = intern_term(kernel, term_env, scope, pred)?;
            let param = intern_term(kernel, term_env, scope, param)?;
            let conclusion = intern_term(kernel, term_env, scope, conclusion)?;
            let exists = lookup_thm(thm_env, exists)?;
            let body = lookup_thm(thm_env, body)?;
            let result = kernel
                .ex_elim(pred, param, conclusion, exists, body)
                .map_err(|err| format!("ex_elim: {err}"))?;
            Ok(vec![("ex_elim".to_owned(), result)])
        }
        Call::FinishWitness {
            exists,
            param,
            body,
        } => {
            let exists = lookup_thm(thm_env, exists)?;
            let body = lookup_thm(thm_env, body)?;
            let param = intern_term(kernel, term_env, scope, param)?;
            macros::finish_witness(kernel, exists, param, body).map(expansion_steps)
        }
        Call::AssumeExists { exists, param } => {
            let exists = lookup_thm(thm_env, exists)?;
            let param = intern_term(kernel, term_env, scope, param)?;
            let expansion = macros::assume_exists(kernel, exists, param)
                .map_err(|err| format!("assume_exists: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::ExElimInfer {
            param,
            conclusion,
            exists,
            body,
        } => {
            let param = intern_term(kernel, term_env, scope, param)?;
            let conclusion = intern_term(kernel, term_env, scope, conclusion)?;
            let exists = lookup_thm(thm_env, exists)?;
            let body = lookup_thm(thm_env, body)?;
            let expansion = macros::ex_elim_infer(kernel, param, conclusion, exists, body)
                .map_err(|err| format!("ex_elim_infer: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::DeductHyp { thm, hypothesis } => {
            let proof = lookup_thm(thm_env, thm)?;
            let hypothesis = lookup_thm(thm_env, hypothesis)?;
            let expansion = macros::deduct_hyp(kernel, proof, hypothesis)
                .map_err(|err| format!("deduct_hyp: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::Assume { prop } => {
            let prop = intern_term(kernel, term_env, scope, prop)?;
            let thm = kernel
                .assume(prop)
                .map_err(|err| format!("assume: {err}"))?;
            Ok(vec![("assume".to_owned(), thm)])
        }
        Call::Deduct { thm, hypothesis } => {
            let proof = lookup_thm(thm_env, thm)?;
            let hypothesis = intern_term(kernel, term_env, scope, hypothesis)?;
            let result = kernel
                .deduct(proof, hypothesis)
                .map_err(|err| format!("deduct: {err}"))?;
            Ok(vec![("deduct".to_owned(), result)])
        }
        Call::NatInd { pred, base, step } => {
            let pred = intern_term(kernel, term_env, scope, pred)?;
            let base = lookup_thm(thm_env, base)?;
            let step = lookup_thm(thm_env, step)?;
            let expansion = macros::nat_ind(kernel, pred, base, step)
                .map_err(|err| format!("nat_ind: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::IffIntro { forward, backward } => {
            let forward = lookup_thm(thm_env, forward)?;
            let backward = lookup_thm(thm_env, backward)?;
            let expansion = macros::iff_intro(kernel, forward, backward)
                .map_err(|err| format!("iff_intro: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::Weaken { thm, proposition } => {
            let thm = lookup_thm(thm_env, thm)?;
            let proposition = intern_term(kernel, term_env, scope, proposition)?;
            let expansion =
                macros::weaken(kernel, thm, proposition).map_err(|err| format!("weaken: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::InstantiateMp { univ, pred, x } => {
            let univ = lookup_thm(thm_env, univ)?;
            let pred = intern_term(kernel, term_env, scope, pred)?;
            let x = intern_term(kernel, term_env, scope, x)?;
            let expansion = macros::instantiate_mp(kernel, univ, pred, x)
                .map_err(|err| format!("instantiate_mp: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::UnfoldPhi { target, f, g, h, x } => {
            let target = lookup_thm(thm_env, target)?;
            let f = intern_term(kernel, term_env, scope, f)?;
            let g = intern_term(kernel, term_env, scope, g)?;
            let h = intern_term(kernel, term_env, scope, h)?;
            let x = intern_term(kernel, term_env, scope, x)?;
            let expansion = macros::unfold_phi(kernel, target, f, g, h, x)
                .map_err(|err| format!("unfold_phi: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::UnfoldI { target, x } => {
            let target = lookup_thm(thm_env, target)?;
            let x = intern_term(kernel, term_env, scope, x)?;
            let expansion =
                macros::unfold_i(kernel, target, x).map_err(|err| format!("unfold_i: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::Exfalso {
            falsity,
            proposition,
        } => {
            let falsity = lookup_thm(thm_env, falsity)?;
            let proposition = intern_term(kernel, term_env, scope, proposition)?;
            let expansion = macros::exfalso(kernel, falsity, proposition)
                .map_err(|err| format!("exfalso: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::Deduct2 { thm, first, second } => {
            let theorem = lookup_thm(thm_env, thm)?;
            let first = intern_term(kernel, term_env, scope, first)?;
            let second = intern_term(kernel, term_env, scope, second)?;
            let expansion = macros::deduct2(kernel, theorem, first, second)
                .map_err(|err| format!("deduct2: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::DeductMp {
            premise,
            implication,
            hypothesis,
        } => {
            let premise = lookup_thm(thm_env, premise)?;
            let implication = lookup_thm(thm_env, implication)?;
            let hypothesis = intern_term(kernel, term_env, scope, hypothesis)?;
            let expansion = macros::deduct_mp(kernel, premise, implication, hypothesis)
                .map_err(|err| format!("deduct_mp: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::RewriteThenMp {
            eq,
            premise,
            implication,
        } => {
            let equation = lookup_thm(thm_env, eq)?;
            let premise = lookup_thm(thm_env, premise)?;
            let implication = lookup_thm(thm_env, implication)?;
            let expansion = macros::rewrite_then_mp(kernel, equation, premise, implication)
                .map_err(|err| format!("rewrite_then_mp: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::Axiom { rule, terms } => {
            let mut ids = Vec::with_capacity(terms.len());
            for (index, expr) in terms.iter().enumerate() {
                let id = term_text::intern_scoped(kernel, term_env, scope, expr)
                    .map_err(|message| format!("argument {}: {message}", index + 1))?;
                ids.push(id);
            }
            let thm = run_axiom(kernel, rule, &ids)?;
            Ok(vec![(rule.clone(), thm)])
        }
        _ => unreachable!("traced macros are dispatched before plain execution"),
    }
}

pub(super) fn intern_term(
    kernel: &mut Kernel,
    term_env: &HashMap<String, TermId>,
    scope: &mut AtomScope,
    expr: &TermExpr,
) -> Result<TermId, String> {
    term_text::intern_scoped(kernel, term_env, scope, expr)
}

pub(super) fn expansion_steps(expansion: macros::Expansion) -> Vec<(String, Thm)> {
    expansion
        .calls
        .into_iter()
        .map(|call| (call.rule.to_owned(), call.thm))
        .collect()
}

pub(super) fn lookup_thm<'a>(env: &'a HashMap<String, Thm>, name: &str) -> Result<&'a Thm, String> {
    env.get(name)
        .ok_or_else(|| format!("unknown or not-yet-proved step `@{name}`"))
}

fn run_axiom(kernel: &mut Kernel, rule: &str, terms: &[TermId]) -> Result<Thm, String> {
    let arity = axiom_arity(rule).ok_or_else(|| format!("unknown rule `{rule}`"))?;
    if terms.len() != arity {
        return Err(format!(
            "rule `{rule}` expects {arity} term argument(s), got {}",
            terms.len()
        ));
    }

    let result = match rule {
        "ax_false_elim" => kernel.ax_false_elim(terms[0]),
        "ax_eq_refl" => kernel.ax_eq_refl(terms[0]),
        "ax_eq_sym" => kernel.ax_eq_sym(terms[0], terms[1]),
        "ax_eq_trans" => kernel.ax_eq_trans(terms[0], terms[1], terms[2]),
        "ax_iff_left" => kernel.ax_iff_left(terms[0], terms[1]),
        "ax_iff_right" => kernel.ax_iff_right(terms[0], terms[1]),
        "ax_I" => kernel.ax_i(terms[0]),
        "ax_K" => kernel.ax_k(terms[0], terms[1]),
        "ax_B" => kernel.ax_b(terms[0], terms[1], terms[2]),
        "ax_C" => kernel.ax_c(terms[0], terms[1], terms[2]),
        "ax_S" => kernel.ax_s(terms[0], terms[1], terms[2]),
        "ax_Phi" => kernel.ax_phi(terms[0], terms[1], terms[2], terms[3]),
        "ax_natp_0" => kernel.ax_natp_0(),
        "ax_natp_plus" => kernel.ax_natp_plus(terms[0], terms[1]),
        "ax_natp_succ" => kernel.ax_natp_succ(),
        "ax_plus_0" => kernel.ax_plus_0(),
        "ax_plus_succ" => kernel.ax_plus_succ(terms[0], terms[1]),
        "ax_mul_0" => kernel.ax_mul_0(terms[0]),
        "ax_mul_succ" => kernel.ax_mul_succ(terms[0], terms[1]),
        "ax_natp_mul" => kernel.ax_natp_mul(terms[0], terms[1]),
        "ax_succ_ne_zero" => kernel.ax_succ_ne_zero(),
        "ax_succ_injective" => kernel.ax_succ_injective(terms[0], terms[1]),
        "ax_le_refl" => kernel.ax_le_refl(terms[0]),
        "ax_le_zero" => kernel.ax_le_zero(terms[0]),
        "ax_le_succ" => kernel.ax_le_succ(terms[0]),
        "ax_le_trans" => kernel.ax_le_trans(terms[0], terms[1], terms[2]),
        "ax_le_antisym" => kernel.ax_le_antisym(terms[0], terms[1]),
        "ax_le_succ_congr" => kernel.ax_le_succ_congr(terms[0], terms[1]),
        "ax_le_succ_reflect" => kernel.ax_le_succ_reflect(terms[0], terms[1]),
        "ax_lt_le_succ" => kernel.ax_lt_le_succ(terms[0], terms[1]),
        "ax_le_succ_lt" => kernel.ax_le_succ_lt(terms[0], terms[1]),
        "ax_not_lt_zero" => kernel.ax_not_lt_zero(terms[0]),
        "ax_le_plus" => kernel.ax_le_plus(terms[0], terms[1], terms[2]),
        "ax_le_plus_cancel" => kernel.ax_le_plus_cancel(terms[0], terms[1], terms[2]),
        "ax_le_plus_left" => kernel.ax_le_plus_left(terms[0], terms[1], terms[2]),
        "ax_le_plus_cancel_left" => kernel.ax_le_plus_cancel_left(terms[0], terms[1], terms[2]),
        "ax_sub_0" => kernel.ax_sub_0(terms[0]),
        "ax_sub_zero" => kernel.ax_sub_zero(terms[0]),
        "ax_sub_succ" => kernel.ax_sub_succ(terms[0], terms[1]),
        "ax_natp_sub" => kernel.ax_natp_sub(terms[0], terms[1]),
        "ax_natp_succ_inv" => kernel.ax_natp_succ_inv(terms[0]),
        "ax_natp_plus_inv" => kernel.ax_natp_plus_inv(terms[0], terms[1]),
        "ax_and_intro" => kernel.ax_and_intro(terms[0], terms[1]),
        "ax_and_left" => kernel.ax_and_left(terms[0], terms[1]),
        "ax_and_right" => kernel.ax_and_right(terms[0], terms[1]),
        "ax_or_intro_left" => kernel.ax_or_intro_left(terms[0], terms[1]),
        "ax_or_intro_right" => kernel.ax_or_intro_right(terms[0], terms[1]),
        "ax_or_elim" => kernel.ax_or_elim(terms[0], terms[1], terms[2]),
        "ax_lem" => kernel.ax_lem(terms[0]),
        "ax_nat_ind" => kernel.ax_nat_ind(terms[0]),
        "ax_forall_inst" => kernel.ax_forall_inst(terms[0], terms[1]),
        "ax_ex_intro" => kernel.ax_ex_intro(terms[0], terms[1]),
        "ax_iff_intro" => kernel.ax_iff_intro(terms[0], terms[1]),
        "ax_imp_1" => kernel.ax_imp_1(terms[0], terms[1]),
        "ax_ext" => kernel.ax_ext(terms[0], terms[1]),
        "ax_empty" => kernel.ax_empty(),
        "ax_pair" => kernel.ax_pair(terms[0], terms[1]),
        "ax_sep" => kernel.ax_sep(terms[0], terms[1]),
        "ax_repl" => kernel.ax_repl(terms[0], terms[1]),
        "ax_union" => kernel.ax_union(terms[0]),
        "ax_power" => kernel.ax_power(terms[0]),
        "ax_infinity" => kernel.ax_infinity(),
        "ax_foundation" => kernel.ax_foundation(terms[0]),
        "ax_choice" => kernel.ax_choice(terms[0]),
        _ => return Err(format!("unknown rule `{rule}`")),
    };
    result.map_err(|err| format!("{rule}: {err}"))
}
