//! Coordinates script execution, import replay and per-session state. Typed rule
//! calls are applied by `script_executor`; parsed inputs and DAG reconstruction
//! live in their own modules.
//!
//! ```text
//! term P = (→ natp A Φ)
//!
//! plus0 = ax_plus_0()
//! inst0 = ax_forall_inst($P, 0)
//! step1 = mp(@plus0, @inst0)
//!
//! h = assume($natp_x)                       # {natp x} ⊢ natp x
//! ...
//! step = deduct(@open_proof, $natp_x)       # Γ ⊢ natp x → P
//! ```
//!
//! Execution stops at the first rejected step. A successful run exposes the
//! final theorem and checked trace; per-step [`Thm`] values stay internal.

use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};

use zeta_core::{Kernel, TermId, Theory, Thm};

use crate::display;
pub use crate::execution::{ExecError, ExecutedStep, Execution, ProofDag, ProofDagNode};
use crate::rules::{is_classical_axiom, rule_kind, theory_name, RuleKind};
pub use crate::script_call::ParseError;
use crate::term_text::{self, AtomScope};

use crate::replay_state::{ReplayCache, RunResult, World, MAX_IMPORT_DEPTH};
pub use crate::script_ast::{Call, Check, ImportBinding, ImportDef, Script, Step, TermDef};

pub use crate::script_parser::parse_script;

// ---------------------------------------------------------------------------
// execution
// ---------------------------------------------------------------------------

/// Executes a script against a kernel, stopping at the first rejected step.
pub fn execute(script: &Script, kernel: &mut Kernel) -> Result<Execution, ExecError> {
    let base = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    execute_with_base(script, kernel, &base)
}

/// Executes a script while resolving imports relative to `base_dir`.
pub fn execute_with_base(
    script: &Script,
    kernel: &mut Kernel,
    base_dir: &Path,
) -> Result<Execution, ExecError> {
    check_root_theory(script, kernel)?;
    let mut cache = ReplayCache::default();
    let mut scope = AtomScope::top();
    let top = World {
        key: "top",
        tag: "top",
    };
    let result = run_script(script, kernel, &mut cache, base_dir, &mut scope, 0, top)?;
    let proof_dag = result.proof_dag;
    Ok(Execution {
        steps: result.steps,
        conclusion: result.conclusion,
        proof_dag,
        used_axioms: result.used_axioms,
        uses_classical: result.uses_classical,
    })
}

/// Rejects a root script whose declared theory differs from the kernel's.
fn check_root_theory(script: &Script, kernel: &Kernel) -> Result<(), ExecError> {
    if script.theory == kernel.theory() {
        return Ok(());
    }
    Err(ExecError {
        line: script.theory_line.unwrap_or(1),
        step: None,
        message: format!(
            "theory mismatch: script declares theory {}, but kernel provides theory {}",
            theory_name(script.theory),
            theory_name(kernel.theory())
        ),
        completed: 0,
    })
}

/// A long-lived checking session.
///
/// Sessions share the term arena and parsed imports, not checked results.
/// Every root replays its dependency graph in a fresh parameter frame so
/// even constraints from intermediate steps and checks are re-established.
pub struct Session {
    kernel: Kernel,
    cache: ReplayCache,
}

impl Default for Session {
    fn default() -> Self {
        Self::new()
    }
}

impl Session {
    /// A session over a fresh kernel.
    pub fn new() -> Self {
        Self::with_theory(Theory::Pa)
    }

    /// A session over a fresh kernel with the given theory.
    pub fn with_theory(theory: Theory) -> Self {
        Self {
            kernel: Kernel::with_theory(theory),
            cache: ReplayCache::default(),
        }
    }

    /// A session whose kernel has GVN enabled.
    pub fn with_gvn() -> Self {
        Self::with_theory_gvn(Theory::Pa)
    }

    /// A session over a fresh kernel with the given theory and GVN enabled.
    pub fn with_theory_gvn(theory: Theory) -> Self {
        let mut kernel = Kernel::with_theory(theory);
        kernel.enable_gvn();
        Self {
            kernel,
            cache: ReplayCache::default(),
        }
    }

    /// The session kernel, e.g. for `rpn` / `pretty` / GVN statistics.
    pub fn kernel(&self) -> &Kernel {
        &self.kernel
    }

    /// The session kernel, mutably.
    pub fn kernel_mut(&mut self) -> &mut Kernel {
        &mut self.kernel
    }

    /// Checks one script in this session.
    pub fn check(&mut self, script: &Script, base_dir: &Path) -> Result<Execution, ExecError> {
        check_root_theory(script, &self.kernel)?;
        let mut scope = AtomScope::top();
        let frame = self.kernel.begin_frame();
        let top = World {
            key: "top",
            tag: "top",
        };
        let outcome = run_script(
            script,
            &mut self.kernel,
            &mut self.cache,
            base_dir,
            &mut scope,
            0,
            top,
        );
        self.cache.end_frame();
        self.kernel.end_frame(frame);
        let result = outcome?;
        let proof_dag = result.proof_dag;
        Ok(Execution {
            steps: result.steps,
            conclusion: result.conclusion,
            proof_dag,
            used_axioms: result.used_axioms,
            uses_classical: result.uses_classical,
        })
    }

    /// Number of distinct imported source texts parsed in this session.
    pub fn cached_imports(&self) -> usize {
        self.cache.len()
    }
}

/// Runs one script (or one import replay) inside its own world.
pub(super) fn run_script(
    script: &Script,
    kernel: &mut Kernel,
    cache: &mut ReplayCache,
    base_dir: &Path,
    scope: &mut AtomScope,
    depth: usize,
    world: World<'_>,
) -> Result<RunResult, ExecError> {
    kernel.begin_world(world.key, world.tag);
    let result = run_script_inner(script, kernel, cache, base_dir, scope, depth, world);
    kernel.end_world();
    result
}

fn run_script_inner(
    script: &Script,
    kernel: &mut Kernel,
    cache: &mut ReplayCache,
    base_dir: &Path,
    scope: &mut AtomScope,
    depth: usize,
    _world: World<'_>,
) -> Result<RunResult, ExecError> {
    if depth > MAX_IMPORT_DEPTH {
        return Err(ExecError {
            line: 1,
            step: None,
            message: format!("import nesting exceeds {MAX_IMPORT_DEPTH} levels"),
            completed: 0,
        });
    }
    let mut uses_classical = false;
    let mut used_axioms: BTreeSet<String> = BTreeSet::new();
    let mut term_env: HashMap<String, TermId> = HashMap::new();

    let mut thm_env: HashMap<String, Thm> = HashMap::new();
    let mut executed = Vec::with_capacity(script.imports.len() + script.steps.len());
    let mut import_graphs = Vec::with_capacity(script.imports.len());
    use crate::script_ast::Declaration;
    for declaration in script.declarations() {
        let import = match declaration {
            Declaration::Term(def) => {
                let term = term_text::intern_scoped(kernel, &term_env, scope, &def.expr).map_err(
                    |message| ExecError {
                        line: def.line,
                        step: Some(format!("term ${}", def.name)),
                        message,
                        completed: executed.len(),
                    },
                )?;
                term_env.insert(def.name.clone(), term);
                continue;
            }
            Declaration::Import(index) => &script.imports[index],
        };
        let classical_allowed = script.classical || !matches!(script.theory, Theory::Pa);
        let replayed = crate::import_replay::resolve(
            import,
            depth,
            executed.len(),
            crate::import_replay::ResolveEnv {
                base_dir,
                kernel,
                cache,
                term_env: &term_env,
                scope,
            },
            crate::import_replay::ImportPolicy {
                caller_theory: script.theory,
                classical_allowed,
            },
            run_script,
        )?;

        for (_, expansion, _) in &replayed.beta_proofs {
            for call in &expansion.calls {
                if matches!(rule_kind(call.rule), Some(RuleKind::Axiom)) {
                    used_axioms.insert(call.rule.to_owned());
                }
            }
        }
        for axiom in &replayed.result.used_axioms {
            used_axioms.insert(axiom.clone());
        }

        let exports = crate::import_exports::apply(
            import,
            &replayed.result,
            replayed.replayed,
            replayed.beta_proofs,
            classical_allowed,
            crate::import_exports::ExportEnv {
                kernel,
                executed: &mut executed,
                thm_env: &mut thm_env,
                term_env: &mut term_env,
            },
        )?;
        import_graphs.push(exports.graph);
        uses_classical |= exports.uses_classical;
        thm_env.insert(import.name.clone(), exports.conclusion);
    }
    let mut last_thm: Option<Thm> = script
        .imports
        .last()
        .and_then(|import| thm_env.get(&import.name).copied());

    let mut dynamic_parents = Vec::with_capacity(script.steps.len());
    for step in &script.steps {
        let result = crate::script_executor::run_step(
            kernel,
            script.theory,
            &term_env,
            scope,
            &thm_env,
            &step.call,
        )
        .map_err(|message| ExecError {
            line: step.line,
            step: Some(step.name.clone()),
            message,
            completed: executed.len(),
        })?;
        dynamic_parents.push(result.parents);
        let parts = result.parts;
        let total = parts.len();
        for (index, (rule, thm)) in parts.into_iter().enumerate() {
            let name = if total == 1 {
                step.name.clone()
            } else {
                format!("{}#{}", step.name, index + 1)
            };
            if is_classical_axiom(&rule) {
                if matches!(script.theory, Theory::Pa) && !script.classical {
                    return Err(ExecError {
                        line: step.line,
                        step: Some(step.name.clone()),
                        message: format!(
                            "classical axiom `{rule}` requires `classical` at the top of the file"
                        ),
                        completed: executed.len(),
                    });
                }
                uses_classical = true;
            }
            if matches!(rule_kind(&rule), Some(RuleKind::Axiom)) {
                used_axioms.insert(rule.clone());
            }
            let hypotheses = kernel
                .hypotheses(&thm)
                .map_err(|err| ExecError {
                    line: step.line,
                    step: Some(step.name.clone()),
                    message: format!("cannot read hypotheses: {err}"),
                    completed: executed.len(),
                })?
                .to_vec();
            executed.push(ExecutedStep {
                name,
                rule,
                prop: thm.prop(),
                hypotheses,
                line: step.line,
            });
            if index + 1 == total {
                thm_env.insert(step.name.clone(), thm);
            }
            last_thm = Some(thm);
        }
    }

    let Some(conclusion) = last_thm else {
        return Err(ExecError {
            line: 1,
            step: None,
            message: "proof has no steps".to_owned(),
            completed: 0,
        });
    };

    validate_conclusion(
        kernel,
        &term_env,
        scope,
        conclusion,
        executed.last().map(|step| step.line).unwrap_or(1),
        executed.len(),
        script.check.as_ref(),
    )?;

    let proof_dag = crate::proof_dag::build(script, &executed, &import_graphs, &dynamic_parents);
    let mut atoms = scope.bindings().clone();
    for def in script.terms.iter().filter(|d| d.private) {
        term_env.remove(&def.name);
        // Don't silently resolve a private alias to a same-named parameter.
        atoms.remove(&def.name);
    }
    Ok(RunResult {
        steps: executed,
        conclusion,
        thms: thm_env,
        terms: term_env,
        atoms,
        uses_classical,
        proof_dag,
        used_axioms: used_axioms.into_iter().collect(),
    })
}

/// Check every module boundary, including those removed by import inlining.
pub(crate) fn validate_conclusion(
    kernel: &mut Kernel,
    term_env: &HashMap<String, TermId>,
    scope: &mut AtomScope,
    conclusion: Thm,
    line: usize,
    completed: usize,
    check: Option<&Check>,
) -> Result<(), ExecError> {
    // A proof script may use `assume`/`deduct` internally, but the final
    // derivation must be closed.  Ask the kernel gate directly so the
    // executor and the trusted core agree on the condition.
    if let Err(err) = kernel.close(&conclusion) {
        return Err(ExecError {
            line,
            step: None,
            message: format!(
                "proof is not closed: {err}\n  use `deduct` to discharge the remaining hypotheses"
            ),
            completed,
        });
    }

    if let Some(check) = check {
        let expected =
            term_text::intern_scoped(kernel, term_env, scope, &check.expr).map_err(|message| {
                ExecError {
                    line: check.line,
                    step: None,
                    message,
                    completed,
                }
            })?;
        kernel.ensure_prop(expected).map_err(|err| ExecError {
            line: check.line,
            step: None,
            message: format!("check target: {err}"),
            completed,
        })?;
        if expected != conclusion.prop()
            && !crate::target_check::equivalent(kernel, expected, conclusion.prop())
        {
            let expected_pretty = display::pretty(kernel, expected);
            let proved_pretty = display::pretty(kernel, conclusion.prop());
            let message = if expected_pretty == proved_pretty {
                format!(
                    "check failed\n  expected: {expected_pretty}\n  proved:   {proved_pretty}\n  expected rpn: {}\n  proved rpn:   {}",
                    kernel.rpn(expected),
                    kernel.rpn(conclusion.prop()),
                )
            } else {
                format!("check failed\n  expected: {expected_pretty}\n  proved:   {proved_pretty}")
            };
            return Err(ExecError {
                line: check.line,
                step: None,
                message,
                completed,
            });
        }
    }
    Ok(())
}
