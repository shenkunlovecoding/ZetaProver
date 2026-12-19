//! Reconstructs auditable proof-DAG metadata from a checked script trace.

use std::collections::HashMap;

use crate::execution::{ExecutedStep, ProofDag, ProofDagNode};
use crate::script_ast::{Call, Script};
use crate::script_executor::Parent;

/// One import's DAG contribution: alias, nested graph, trace length and the
/// exported evidence steps with their parent lists.
pub(super) type ImportDag = (
    String,
    Option<ProofDag>,
    usize,
    Vec<(String, Vec<Vec<usize>>)>,
);

pub(super) fn build(
    script: &Script,
    steps: &[ExecutedStep],
    imports: &[ImportDag],
    dynamic: &[Option<Vec<Vec<Parent>>>],
) -> Option<ProofDag> {
    if imports.len() != script.imports.len() || steps.is_empty() {
        return None;
    }
    let mut names = HashMap::new();
    let mut nodes = Vec::new();
    let mut offset = 0;
    let mut last = None;
    for (alias, imported, trace_len, evidence) in imports {
        for (name, parents) in evidence {
            if parents.is_empty() {
                return None;
            }
            let base = nodes.len();
            for (index, local) in parents.iter().enumerate() {
                let checked = steps.get(offset)?;
                let expected = if parents.len() == 1 {
                    format!("{alias}::{name}")
                } else {
                    format!("{alias}::{name}#{}", index + 1)
                };
                if checked.name != expected || local.iter().any(|p| *p >= index) {
                    return None;
                }
                nodes.push(ProofDagNode {
                    name: checked.name.clone(),
                    rule: checked.rule.clone(),
                    parents: local.iter().map(|p| base + p).collect(),
                    closed: checked.hypotheses.is_empty(),
                });
                offset += 1;
            }
            names.insert(format!("{alias}::{name}"), nodes.len() - 1);
        }
        let graph = imported.as_ref()?;
        let base = nodes.len();
        for node in &graph.nodes {
            nodes.push(ProofDagNode {
                name: format!("{}::{}", alias, node.name),
                rule: node.rule.clone(),
                parents: node.parents.iter().map(|p| base + p).collect(),
                closed: node.closed,
            });
        }
        for (name, id) in &graph.exports {
            names.insert(format!("{}::{}", alias, name), base + id);
        }
        names.insert(alias.clone(), base + graph.root);
        last = Some(base + graph.root);
        offset += trace_len;
    }
    if dynamic.len() != script.steps.len() {
        return None;
    }
    for (source, local_parents) in script.steps.iter().zip(dynamic) {
        if matches!(
            source.call,
            Call::NormalizeTermEq { .. }
                | Call::Normalize { .. }
                | Call::FoldPred { .. }
                | Call::UnfoldPred { .. }
                | Call::UnfoldExists { .. }
                | Call::Inst { .. }
                | Call::Specialize { .. }
                | Call::Witness { .. }
                | Call::Generalize { .. }
                | Call::GeneralizeAs { .. }
                | Call::ExistsIntro { .. }
        ) {
            let external = match &source.call {
                Call::Normalize { target }
                | Call::FoldPred { target, .. }
                | Call::UnfoldPred { target, .. }
                | Call::UnfoldExists { target, .. } => Some(*names.get(target)?),
                Call::Inst { univ, .. } => Some(*names.get(univ)?),
                Call::Specialize { thm, .. } => Some(*names.get(thm)?),
                Call::Generalize { thm, .. } | Call::GeneralizeAs { thm, .. } => {
                    Some(*names.get(thm)?)
                }
                Call::ExistsIntro { proof, .. } => Some(*names.get(proof)?),
                _ => None,
            };
            let parents = local_parents.as_ref()?;
            if parents.is_empty() {
                return None;
            }
            let base = nodes.len();
            for (index, local) in parents.iter().enumerate() {
                let checked = steps.get(offset)?;
                let expected = if parents.len() == 1 {
                    source.name.clone()
                } else {
                    format!("{}#{}", source.name, index + 1)
                };
                if checked.name != expected {
                    return None;
                }
                let resolved = local
                    .iter()
                    .map(|p| match p {
                        Parent::Local(id) => (*id < index).then(|| base + id),
                        Parent::Input => external,
                        Parent::Named(name) => names.get(name).copied(),
                    })
                    .collect::<Option<Vec<_>>>()?;
                nodes.push(ProofDagNode {
                    name: checked.name.clone(),
                    rule: checked.rule.clone(),
                    parents: resolved,
                    closed: checked.hypotheses.is_empty(),
                });
                offset += 1;
            }
            let id = nodes.len() - 1;
            names.insert(source.name.clone(), id);
            last = Some(id);
            continue;
        }
        // Match only checked rule traces; propositions alone do not identify dependencies.
        let macro_parts: Option<Vec<(&str, Vec<usize>)>> = match &source.call {
            Call::IffIntro { forward, backward } => {
                let f = *names.get(forward)?;
                let b = *names.get(backward)?;
                let base = nodes.len();
                Some(vec![
                    ("ax_iff_intro", vec![]),
                    ("mp", vec![f, base]),
                    ("mp", vec![b, base + 1]),
                ])
            }
            Call::Weaken { thm, .. } => {
                let input = *names.get(thm)?;
                let base = nodes.len();
                Some(vec![("ax_imp_1", vec![]), ("mp", vec![input, base])])
            }
            Call::InstantiateMp { univ, .. } => {
                let input = *names.get(univ)?;
                let base = nodes.len();
                Some(vec![("ax_forall_inst", vec![]), ("mp", vec![input, base])])
            }
            Call::UnfoldPhi { target, .. } | Call::UnfoldI { target, .. } => {
                let input = *names.get(target)?;
                let base = nodes.len();
                let rule = if matches!(source.call, Call::UnfoldPhi { .. }) {
                    "ax_Phi"
                } else {
                    "ax_I"
                };
                Some(vec![(rule, vec![]), ("rewrite", vec![base, input])])
            }
            Call::Exfalso { falsity, .. } => {
                let input = *names.get(falsity)?;
                let base = nodes.len();
                Some(vec![("ax_false_elim", vec![]), ("mp", vec![input, base])])
            }
            Call::AssumeExists { .. } => Some(vec![("assume", vec![])]),
            Call::FinishWitness { exists, body, .. } => Some(vec![
                ("deduct", vec![*names.get(body)?]),
                ("ex_elim", vec![*names.get(exists)?, nodes.len()]),
            ]),
            Call::DeductHyp { thm, .. } => {
                let input = *names.get(thm)?;
                Some(vec![("deduct", vec![input])])
            }
            Call::ExElimInfer { exists, body, .. } => {
                let e = *names.get(exists)?;
                let b = *names.get(body)?;
                Some(vec![("ex_elim", vec![e, b])])
            }
            Call::Deduct2 { thm, .. } => {
                let input = *names.get(thm)?;
                let base = nodes.len();
                Some(vec![("deduct", vec![input]), ("deduct", vec![base])])
            }
            Call::DeductMp {
                premise,
                implication,
                ..
            } => {
                let p = *names.get(premise)?;
                let i = *names.get(implication)?;
                let base = nodes.len();
                Some(vec![("mp", vec![p, i]), ("deduct", vec![base])])
            }
            Call::NatInd { base, step, .. } => {
                let initial = *names.get(base)?;
                let induction = *names.get(step)?;
                let node = nodes.len();
                Some(vec![
                    ("ax_nat_ind", vec![]),
                    ("mp", vec![initial, node]),
                    ("mp", vec![induction, node + 1]),
                ])
            }
            Call::RewriteThenMp {
                eq,
                premise,
                implication,
            } => {
                let e = *names.get(eq)?;
                let p = *names.get(premise)?;
                let i = *names.get(implication)?;
                let base = nodes.len();
                Some(vec![("rewrite", vec![e, p]), ("mp", vec![base, i])])
            }
            _ => None,
        };
        if let Some(parts) = macro_parts {
            let part_count = parts.len();
            for (index, (rule, parents)) in parts.into_iter().enumerate() {
                let checked = steps.get(offset)?;
                let expected = if part_count == 1 {
                    source.name.clone()
                } else {
                    format!("{}#{}", source.name, index + 1)
                };
                if checked.name != expected || checked.rule != rule {
                    return None;
                }
                nodes.push(ProofDagNode {
                    name: checked.name.clone(),
                    rule: rule.to_owned(),
                    parents,
                    closed: checked.hypotheses.is_empty(),
                });
                offset += 1;
            }
            let id = nodes.len() - 1;
            names.insert(source.name.clone(), id);
            last = Some(id);
            continue;
        }
        let checked = steps.get(offset)?;
        if source.name != checked.name || source.call.rule_name() != checked.rule {
            return None;
        }
        let refs: Vec<&str> = match &source.call {
            Call::Axiom { .. } | Call::Assume { .. } => vec![],
            Call::Mp { ante, imp } => vec![ante, imp],
            Call::Congr { eq, .. } | Call::CongrFun { eq, .. } => vec![eq],
            Call::Rewrite { eq, target } | Call::RewriteAt { eq, target, .. } => vec![eq, target],
            Call::ForallIntro { thm, .. } | Call::Deduct { thm, .. } => vec![thm],
            Call::ExElimInfer { exists, body, .. } | Call::ExElim { exists, body, .. } => {
                vec![exists, body]
            }
            Call::AssumeExists { exists, .. } => vec![exists],
            Call::ExistsIntro { proof, .. } => vec![proof],
            _ => return None,
        };
        let parents = refs
            .iter()
            .map(|name| names.get(*name).copied())
            .collect::<Option<Vec<_>>>()?;
        let id = nodes.len();
        nodes.push(ProofDagNode {
            name: source.name.clone(),
            rule: checked.rule.clone(),
            parents,
            closed: checked.hypotheses.is_empty(),
        });
        names.insert(source.name.clone(), id);
        last = Some(id);
        offset += 1;
    }
    if offset != steps.len() {
        return None;
    }
    Some(ProofDag {
        root: last?,
        nodes,
        exports: names,
    })
}
