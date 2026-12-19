//! Reads, specializes, caches and recursively replays one imported script.

use std::collections::HashMap;
use std::path::Path;

use zeta_core::{Kernel, TermId, Theory};

use crate::execution::ExecError;
use crate::macros::Expansion;
use crate::replay_state::{ImportContext, ReplayCache, RunResult, World};
use crate::script_ast::{ImportDef, Script};
use crate::term_text::AtomScope;

pub(super) type ReplayScript = for<'a> fn(
    &Script,
    &mut Kernel,
    &mut ReplayCache,
    &Path,
    &mut AtomScope,
    usize,
    World<'a>,
) -> Result<RunResult, ExecError>;

pub(super) struct ImportedModule {
    pub(super) result: RunResult,
    pub(super) replayed: bool,
    pub(super) beta_proofs: Vec<(String, Expansion, Vec<Vec<usize>>)>,
}

/// Borrowed state needed while resolving one import edge.
pub(super) struct ResolveEnv<'a> {
    pub(super) base_dir: &'a Path,
    pub(super) kernel: &'a mut Kernel,
    pub(super) cache: &'a mut ReplayCache,
    pub(super) term_env: &'a HashMap<String, TermId>,
    pub(super) scope: &'a mut AtomScope,
}

/// Policy of the importing source file (its declared theory and effective
/// classical permission).
#[derive(Clone, Copy)]
pub(super) struct ImportPolicy {
    pub(super) caller_theory: Theory,
    pub(super) classical_allowed: bool,
}

pub(super) fn resolve(
    import: &ImportDef,
    depth: usize,
    completed: usize,
    env: ResolveEnv<'_>,
    policy: ImportPolicy,
    replay_script: ReplayScript,
) -> Result<ImportedModule, ExecError> {
    let import_path = env.base_dir.join(&import.path);
    let source = std::fs::read_to_string(&import_path).map_err(|err| ExecError {
        line: import.line,
        step: Some(format!("import {}", import.name)),
        message: format!("cannot read imported proof `{}`: {err}", import.path),
        completed,
    })?;

    let imported_script = env.cache.parse(&source).map_err(|err| ExecError {
        line: import.line,
        step: Some(format!("import {}", import.name)),
        message: format!("cannot parse imported proof `{}`: {err}", import.path),
        completed,
    })?;
    let declared_theory = imported_script.theory;
    if !crate::rules::import_allowed(policy.caller_theory, declared_theory) {
        return Err(ExecError {
            line: import.line,
            step: Some(format!("import {}", import.name)),
            message: format!(
                "rule `import` is not allowed: required theory {}, actual theory {} (imported proof `{}` declares `theory {}`)",
                crate::rules::theory_name(policy.caller_theory),
                crate::rules::theory_name(declared_theory),
                import.path,
                crate::rules::theory_name(declared_theory).to_ascii_lowercase(),
            ),
            completed,
        });
    }

    let prepared = crate::import_bindings::prepare(import, env.kernel, env.term_env, env.scope)
        .map_err(|message| ExecError {
            line: import.line,
            step: Some(format!("import {}", import.name)),
            message,
            completed,
        })?;
    let bindings = prepared.terms;
    let beta_proofs = prepared.beta_proofs;
    // Nested imports are relative to the directory containing the link,
    // not the directory of its target. Resolve only the parent in the key.
    let imported_base = import_path.parent().unwrap_or(env.base_dir);
    let cache_path = match (imported_base.canonicalize(), import_path.file_name()) {
        (Ok(base), Some(name)) => base.join(name),
        _ => import_path.clone(),
    };

    let cache_context = ImportContext {
        declared_theory,
        caller_theory: policy.caller_theory,
        classical_allowed: policy.classical_allowed,
    };
    if let Some(result) = env
        .cache
        .get(&cache_path, &source, &bindings, cache_context)
    {
        return Ok(ImportedModule {
            result,
            replayed: false,
            beta_proofs,
        });
    }

    let module_key = ReplayCache::module_key(&source);
    let module_tag = import_path
        .file_stem()
        .map(|stem| stem.to_string_lossy().into_owned())
        .unwrap_or_else(|| import.name.clone());
    let module_world = World {
        key: &module_key,
        tag: &module_tag,
    };
    let mut import_scope = AtomScope::scoped_module(&import.name, &module_key);
    for (name, term) in &bindings {
        import_scope.substitute(name, *term);
    }
    let result = replay_script(
        &imported_script,
        env.kernel,
        env.cache,
        imported_base,
        &mut import_scope,
        depth + 1,
        module_world,
    )
    .map_err(|err| ExecError {
        line: import.line,
        step: Some(format!("import {}", import.name)),
        message: format!("imported proof `{}` failed: {err}", import.path),
        completed,
    })?;
    let unused = import_scope.unused_substitutions();
    if !unused.is_empty() {
        return Err(ExecError {
            line: import.line,
            step: Some(format!("import {}", import.name)),
            message: format!(
                "import of `{}` binds {}, but that is not a free parameter of the imported proof",
                import.path,
                unused
                    .iter()
                    .map(|name| format!("`{name}`"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            completed,
        });
    }
    env.cache.insert(
        &cache_path,
        source,
        &bindings,
        cache_context,
        result.clone(),
    );
    Ok(ImportedModule {
        result,
        replayed: true,
        beta_proofs,
    })
}
