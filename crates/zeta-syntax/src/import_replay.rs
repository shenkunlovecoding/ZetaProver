//! Reads, specializes, caches and recursively replays one imported script.

use std::collections::HashMap;
use std::path::Path;

use zeta_core::{Kernel, TermId};

use crate::execution::ExecError;
use crate::macros::Expansion;
use crate::replay_state::{ReplayCache, RunResult, World};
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

pub(super) fn resolve(
    import: &ImportDef,
    base_dir: &Path,
    depth: usize,
    completed: usize,
    kernel: &mut Kernel,
    cache: &mut ReplayCache,
    term_env: &HashMap<String, TermId>,
    scope: &mut AtomScope,
    replay_script: ReplayScript,
) -> Result<ImportedModule, ExecError> {
    let import_path = base_dir.join(&import.path);
    let source = std::fs::read_to_string(&import_path).map_err(|err| ExecError {
        line: import.line,
        step: Some(format!("import {}", import.name)),
        message: format!("cannot read imported proof `{}`: {err}", import.path),
        completed,
    })?;

    let prepared =
        crate::import_bindings::prepare(import, kernel, term_env, scope).map_err(|message| {
            ExecError {
                line: import.line,
                step: Some(format!("import {}", import.name)),
                message,
                completed,
            }
        })?;
    let bindings = prepared.terms;
    let beta_proofs = prepared.beta_proofs;
    let canonical = std::fs::canonicalize(&import_path).unwrap_or_else(|_| import_path.clone());

    if let Some(result) = cache.get(&canonical, &source, &bindings) {
        return Ok(ImportedModule {
            result,
            replayed: false,
            beta_proofs,
        });
    }

    let imported_script = crate::script_parser::parse_script(&source).map_err(|err| ExecError {
        line: import.line,
        step: Some(format!("import {}", import.name)),
        message: format!("cannot parse imported proof `{}`: {err}", import.path),
        completed,
    })?;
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
    let imported_base = import_path.parent().unwrap_or(base_dir);
    let result = replay_script(
        &imported_script,
        kernel,
        cache,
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
    cache.insert(&canonical, source, &bindings, result.clone());
    Ok(ImportedModule {
        result,
        replayed: true,
        beta_proofs,
    })
}
