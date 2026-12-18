//! Adds a successfully replayed import to the caller's theorem environment and trace.

use std::collections::HashMap;

use zeta_core::{Kernel, TermId, Thm};

use crate::execution::{ExecError, ExecutedStep};
use crate::macros::Expansion;
use crate::proof_dag::ImportDag;
use crate::replay_state::RunResult;
use crate::script_ast::ImportDef;

pub(super) struct ImportedExports {
    pub(super) conclusion: Thm,
    pub(super) graph: ImportDag,
    pub(super) uses_classical: bool,
}

/// Borrowed destinations updated by a checked import.
pub(super) struct ExportEnv<'a> {
    pub(super) kernel: &'a Kernel,
    pub(super) executed: &'a mut Vec<ExecutedStep>,
    pub(super) thm_env: &'a mut HashMap<String, Thm>,
    pub(super) term_env: &'a mut HashMap<String, TermId>,
}

pub(super) fn apply(
    import: &ImportDef,
    imported: &RunResult,
    replayed: bool,
    beta_proofs: Vec<(String, Expansion, Vec<Vec<usize>>)>,
    classical_allowed: bool,
    env: ExportEnv<'_>,
) -> Result<ImportedExports, ExecError> {
    let ExportEnv {
        kernel,
        executed,
        thm_env,
        term_env,
    } = env;
    let mut beta_graphs = Vec::new();
    for (name, expansion, parents) in beta_proofs {
        if imported.thms.contains_key(&name) {
            return Err(ExecError {
                line: import.line,
                step: Some(format!("import {}", import.name)),
                message: format!("beta evidence name `{name}` conflicts with imported theorem"),
                completed: executed.len(),
            });
        }
        let evidence = expansion.result();
        let length = expansion.calls.len();
        for (index, call) in expansion.calls.into_iter().enumerate() {
            executed.push(ExecutedStep {
                name: if length == 1 {
                    format!("{}::{name}", import.name)
                } else {
                    format!("{}::{name}#{}", import.name, index + 1)
                },
                rule: call.rule.to_owned(),
                prop: call.thm.prop(),
                hypotheses: kernel
                    .hypotheses(&call.thm)
                    .expect("local theorem")
                    .to_vec(),
                line: import.line,
            });
        }
        thm_env.insert(format!("{}::{name}", import.name), evidence);
        beta_graphs.push((name, parents));
    }

    let graph = (
        import.name.clone(),
        imported.proof_dag.clone(),
        imported.steps.len(),
        beta_graphs,
    );
    let rule_prefix = if replayed { "import" } else { "import/cached" };
    for step in &imported.steps {
        executed.push(ExecutedStep {
            name: format!("{}::{}", import.name, step.name),
            rule: format!("{rule_prefix}/{}", step.rule),
            prop: step.prop,
            hypotheses: step.hypotheses.clone(),
            line: import.line,
        });
    }
    for (name, thm) in &imported.thms {
        thm_env.insert(format!("{}::{}", import.name, name), *thm);
    }
    for (name, term) in &imported.terms {
        term_env.insert(format!("{}::{}", import.name, name), *term);
    }
    for (name, term) in &imported.atoms {
        term_env
            .entry(format!("{}::{}", import.name, name))
            .or_insert(*term);
    }
    if imported.uses_classical && !classical_allowed {
        return Err(ExecError {
            line: import.line,
            step: Some(format!("import {}", import.name)),
            message: format!(
                "imported proof `{}` depends on classical axioms; add `classical` at the top of this file to import it",
                import.path
            ),
            completed: executed.len(),
        });
    }

    Ok(ImportedExports {
        conclusion: imported.conclusion,
        graph,
        uses_classical: imported.uses_classical,
    })
}
