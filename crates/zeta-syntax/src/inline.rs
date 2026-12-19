//! Recursive import inlining: turn a proof with imports into a standalone proof.
//!
//! This is untrusted tooling.  It parses the dependency tree, renames private
//! symbols so the flattened script has no collisions, substitutes import
//! parameters (including beta-normalized ones), and executes the flattened
//! steps through the kernel to preserve the exact elaboration and sort state.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};

use zeta_core::{Kernel, TermId, Theory};

use crate::macros::normalize_term_eq_traced;
use crate::rules::{import_allowed, is_classical_axiom, theory_name};
use crate::script_ast::{Call, Check, ImportDef, Script, SpecializeArg, TermDef};
use crate::term_text::{self, parse_term, AtomScope, TermExpr};

const MAX_INLINE_DEPTH: usize = 32;

/// An error while inlining imports.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InlineError {
    /// One-based source line in the module that failed.
    pub line: usize,
    /// Step or import label, when available.
    pub step: Option<String>,
    /// Explanation.
    pub message: String,
}

impl fmt::Display for InlineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.step {
            Some(step) => write!(f, "line {}: step `{}`: {}", self.line, step, self.message),
            None => write!(f, "line {}: {}", self.line, self.message),
        }
    }
}

impl std::error::Error for InlineError {}

struct LoadedModule {
    script: Script,
    source_digest: String,
    free_atoms: BTreeSet<String>,
    children: Vec<LoadedChild>,
}

struct LoadedChild {
    import: ImportDef,
    module: LoadedModule,
}

/// Inline all imports of a script read from `source`, resolving relative to
/// `base_dir`, and return the standalone proof text.
pub fn inline_with_base(source: &str, base_dir: &Path) -> Result<String, InlineError> {
    inline_source(source, base_dir, None)
}

/// Inline all imports of a proof file and return the standalone proof text.
pub fn inline_file(path: &Path) -> Result<String, InlineError> {
    let source = std::fs::read_to_string(path).map_err(|err| InlineError {
        line: 1,
        step: None,
        message: format!("cannot read `{}`: {err}", path.display()),
    })?;
    let base_dir = path.parent().unwrap_or_else(|| Path::new("."));
    let root_path = std::fs::canonicalize(path).ok();
    inline_source(&source, base_dir, root_path)
}

fn inline_source(
    source: &str,
    base_dir: &Path,
    root_canonical: Option<PathBuf>,
) -> Result<String, InlineError> {
    let root_script = crate::script_parser::parse_script(source).map_err(|err| InlineError {
        line: err.line,
        step: None,
        message: err.message,
    })?;
    let theory = root_script.theory;
    let theory_line = root_script.theory_line;
    let classical = root_script.classical;
    let mut stack = Vec::new();
    if let Some(path) = root_canonical {
        stack.push(path);
    }
    let loaded = load_script(
        root_script,
        module_digest(source),
        base_dir,
        0,
        &mut stack,
        theory,
    )?;
    stack.clear();

    let mut used = HashSet::new();
    collect_reserved_names(&loaded, &mut used);
    let kernel = Kernel::with_theory(theory);
    let mut state = InlineState {
        kernel,
        term_env: HashMap::new(),
        thm_env: HashMap::new(),
        used,
        counter: 0,
        canonical_atoms: HashMap::new(),
        terms: Vec::new(),
        steps: Vec::new(),
        root_check: None,
    };
    let root_atoms: HashMap<String, TermExpr> = loaded
        .free_atoms
        .iter()
        .map(|name| (name.clone(), TermExpr::Atom(name.clone())))
        .collect();
    let _exports = flatten_module(&mut state, &loaded, root_atoms, true)?;

    Ok(render_output(
        &state,
        theory,
        theory_line.is_some(),
        classical,
    ))
}

fn load_script(
    script: Script,
    source_digest: String,
    base_dir: &Path,
    depth: usize,
    stack: &mut Vec<PathBuf>,
    root_theory: Theory,
) -> Result<LoadedModule, InlineError> {
    let free_atoms = collect_free_atoms(&script, root_theory);
    let mut children = Vec::with_capacity(script.imports.len());
    for import in &script.imports {
        if depth >= MAX_INLINE_DEPTH {
            return Err(InlineError {
                line: import.line,
                step: Some(format!("import {}", import.name)),
                message: format!("import nesting exceeds {MAX_INLINE_DEPTH} levels"),
            });
        }
        let import_path = base_dir.join(&import.path);
        let canonical = std::fs::canonicalize(&import_path).unwrap_or_else(|_| import_path.clone());
        if stack.contains(&canonical) {
            return Err(InlineError {
                line: import.line,
                step: Some(format!("import {}", import.name)),
                message: format!("import cycle detected at `{}`", import.path),
            });
        }
        let source = std::fs::read_to_string(&import_path).map_err(|err| InlineError {
            line: import.line,
            step: Some(format!("import {}", import.name)),
            message: format!("cannot read imported proof `{}`: {err}", import.path),
        })?;
        let child_script =
            crate::script_parser::parse_script(&source).map_err(|err| InlineError {
                line: import.line,
                step: Some(format!("import {}", import.name)),
                message: format!("cannot parse imported proof `{}`: {err}", import.path),
            })?;
        if !import_allowed(script.theory, child_script.theory) {
            return Err(InlineError {
                line: import.line,
                step: Some(format!("import {}", import.name)),
                message: format!(
                    "rule `import` is not allowed: required theory {}, actual theory {} (imported proof `{}` declares `theory {}`)",
                    theory_name(script.theory),
                    theory_name(child_script.theory),
                    import.path,
                    theory_name(child_script.theory).to_ascii_lowercase(),
                ),
            });
        }
        stack.push(canonical);
        let child_base = import_path.parent().unwrap_or(base_dir);
        let child = load_script(
            child_script,
            module_digest(&source),
            child_base,
            depth + 1,
            stack,
            root_theory,
        )?;
        stack.pop();
        children.push(LoadedChild {
            import: import.clone(),
            module: child,
        });
    }
    Ok(LoadedModule {
        script,
        source_digest,
        free_atoms,
        children,
    })
}

fn module_digest(source: &str) -> String {
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    source.hash(&mut hasher);
    format!("{:016x}", hasher.finish())
}

fn collect_free_atoms(script: &Script, theory: Theory) -> BTreeSet<String> {
    let kernel = Kernel::with_theory(theory);
    let mut out = BTreeSet::new();
    let mut bound: HashMap<String, usize> = HashMap::new();
    for def in &script.terms {
        collect_expr_atoms(&def.expr, &kernel, &mut bound, &mut out);
    }
    for import in &script.imports {
        for binding in &import.bindings {
            collect_expr_atoms(&binding.expr, &kernel, &mut bound, &mut out);
        }
    }
    for step in &script.steps {
        for_each_call_term(&step.call, &mut |expr| {
            collect_expr_atoms(expr, &kernel, &mut bound, &mut out);
        });
    }
    if let Some(check) = &script.check {
        collect_expr_atoms(&check.expr, &kernel, &mut bound, &mut out);
    }
    out
}

fn collect_expr_atoms(
    expr: &TermExpr,
    kernel: &Kernel,
    bound: &mut HashMap<String, usize>,
    out: &mut BTreeSet<String>,
) {
    match expr {
        TermExpr::Atom(name) => {
            if bound.get(name).copied().unwrap_or(0) > 0 {
                return;
            }
            if matches!(name.as_str(), "¬" | "≥" | ">" | "↔") {
                return;
            }
            if kernel.is_constant_name(name) {
                return;
            }
            out.insert(name.clone());
        }
        TermExpr::Ref(_) => {}
        TermExpr::List(items) => {
            if items.len() == 3 {
                if let TermExpr::Atom(head) = &items[2] {
                    if matches!(head.as_str(), "≥" | ">") {
                        collect_expr_atoms(&items[0], kernel, bound, out);
                        collect_expr_atoms(&items[1], kernel, bound, out);
                        return;
                    }
                }
            }
            for item in items {
                collect_expr_atoms(item, kernel, bound, out);
            }
        }
        TermExpr::Lambda { param, body } => {
            *bound.entry(param.clone()).or_insert(0) += 1;
            collect_expr_atoms(body, kernel, bound, out);
            let count = bound.get_mut(param).expect("bound entry exists");
            *count -= 1;
            if *count == 0 {
                bound.remove(param);
            }
        }
    }
}

fn collect_reserved_names(module: &LoadedModule, used: &mut HashSet<String>) {
    let script = &module.script;
    for def in &script.terms {
        used.insert(def.name.clone());
        collect_expr_names(&def.expr, used);
    }
    for import in &script.imports {
        used.insert(import.name.clone());
        for binding in &import.bindings {
            used.insert(binding.name.clone());
            collect_expr_names(&binding.expr, used);
        }
    }
    for step in &script.steps {
        used.insert(step.name.clone());
        for_each_call_term(&step.call, &mut |expr| collect_expr_names(expr, used));
    }
    if let Some(check) = &script.check {
        collect_expr_names(&check.expr, used);
    }
    for child in &module.children {
        collect_reserved_names(&child.module, used);
    }
}

fn collect_expr_names(expr: &TermExpr, used: &mut HashSet<String>) {
    match expr {
        TermExpr::Atom(name) => {
            used.insert(name.clone());
        }
        TermExpr::Ref(name) => {
            used.insert(name.clone());
        }
        TermExpr::List(items) => {
            for item in items {
                collect_expr_names(item, used);
            }
        }
        TermExpr::Lambda { param, body } => {
            used.insert(param.clone());
            collect_expr_names(body, used);
        }
    }
}

struct InlineState {
    kernel: Kernel,
    term_env: HashMap<String, TermId>,
    thm_env: HashMap<String, zeta_core::Thm>,
    used: HashSet<String>,
    counter: usize,
    canonical_atoms: HashMap<(String, String), String>,
    terms: Vec<TermDef>,
    steps: Vec<(String, Call)>,
    root_check: Option<Check>,
}

impl InlineState {
    fn fresh_name(&mut self, base: &str) -> String {
        let clean: String = base
            .chars()
            .map(|ch| {
                if ch.is_ascii_alphanumeric() || ch == '_' {
                    ch
                } else {
                    '_'
                }
            })
            .collect();
        let clean = if clean.is_empty() {
            "x".to_owned()
        } else {
            clean
        };
        loop {
            let candidate = format!("__zp_inl_{}_{}", self.counter, clean);
            self.counter += 1;
            if self.used.contains(&candidate) || self.kernel.is_constant_name(&candidate) {
                continue;
            }
            self.used.insert(candidate.clone());
            return candidate;
        }
    }

    fn canonical_atom(&mut self, digest: &str, name: &str) -> String {
        let key = (digest.to_owned(), name.to_owned());
        if let Some(existing) = self.canonical_atoms.get(&key) {
            return existing.clone();
        }
        let fresh = self.fresh_name(&format!("atom_{name}"));
        self.canonical_atoms.insert(key, fresh.clone());
        fresh
    }
}

struct ModuleExports {
    steps: HashMap<String, String>,
    terms: HashMap<String, TermExpr>,
    final_step: String,
    uses_classical: bool,
}

fn flatten_module(
    state: &mut InlineState,
    module: &LoadedModule,
    atom_map: HashMap<String, TermExpr>,
    is_root: bool,
) -> Result<ModuleExports, InlineError> {
    let script = &module.script;
    let mut local_terms: HashMap<String, String> = HashMap::new();
    for def in &script.terms {
        let name = if is_root {
            def.name.clone()
        } else {
            state.fresh_name(&format!("term_{}", def.name))
        };
        local_terms.insert(def.name.clone(), name);
    }
    let mut local_steps: HashMap<String, String> = HashMap::new();
    for step in &script.steps {
        let name = if is_root {
            step.name.clone()
        } else {
            state.fresh_name(&format!("step_{}", step.name))
        };
        local_steps.insert(step.name.clone(), name);
    }

    let mut ref_map = HashMap::new();
    let mut exports_terms: HashMap<String, TermExpr> = HashMap::new();
    for atom in &module.free_atoms {
        let replacement = atom_map
            .get(atom)
            .cloned()
            .unwrap_or_else(|| TermExpr::Atom(atom.clone()));
        exports_terms.insert(atom.clone(), replacement);
    }
    let mut step_map = local_steps.clone();
    let mut uses_classical = false;

    use crate::script_ast::Declaration;
    for declaration in script.declarations() {
        let child = match declaration {
            Declaration::Term(def) => {
                let fresh = local_terms[&def.name].clone();
                let rewritten =
                    rewrite_expr(&def.expr, &atom_map, &ref_map, state).map_err(|message| {
                        InlineError {
                            line: def.line,
                            step: Some(format!("term ${}", def.name)),
                            message,
                        }
                    })?;
                let term_id = term_text::intern_scoped(
                    &mut state.kernel,
                    &state.term_env,
                    &mut AtomScope::top(),
                    &rewritten,
                )
                .map_err(|message| InlineError {
                    line: def.line,
                    step: Some(format!("term ${}", def.name)),
                    message,
                })?;
                state.term_env.insert(fresh.clone(), term_id);
                let rpn = state.kernel.rpn(term_id);
                let rendered = parse_term(&rpn).map_err(|err| InlineError {
                    line: def.line,
                    step: Some(format!("term ${}", def.name)),
                    message: format!("cannot render normalized term: {err}"),
                })?;
                state.terms.push(TermDef {
                    private: !is_root || def.private,
                    name: fresh.clone(),
                    expr: rendered,
                    line: def.line,
                });
                ref_map.insert(def.name.clone(), TermExpr::Ref(fresh));
                if def.private {
                    exports_terms.remove(&def.name);
                } else {
                    exports_terms.insert(def.name.clone(), ref_map[&def.name].clone());
                }
                continue;
            }
            Declaration::Import(index) => &module.children[index],
        };
        let import = &child.import;
        let mut unused: Vec<String> = import
            .bindings
            .iter()
            .filter(|binding| !child.module.free_atoms.contains(&binding.name))
            .map(|binding| binding.name.clone())
            .collect();
        unused.sort();
        if !unused.is_empty() {
            return Err(InlineError {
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
            });
        }

        let mut bindings: HashMap<String, TermExpr> = HashMap::new();
        let mut pending_beta: Vec<(String, TermExpr)> = Vec::new();
        let mut beta_evidence: Vec<(String, String)> = Vec::new();
        for binding in &import.bindings {
            if state.kernel.is_constant_name(&binding.name) {
                return Err(InlineError {
                    line: import.line,
                    step: Some(format!("import {}", import.name)),
                    message: format!(
                        "cannot bind the reserved constant `{}`; only free parameters of the imported proof may be bound",
                        binding.name
                    ),
                });
            }
            let rewritten =
                rewrite_expr(&binding.expr, &atom_map, &ref_map, state).map_err(|message| {
                    InlineError {
                        line: import.line,
                        step: Some(format!("import {}", import.name)),
                        message: format!("import parameter `{}`: {message}", binding.name),
                    }
                })?;
            let replacement = if binding.beta {
                let bound_term = term_text::intern_scoped(
                    &mut state.kernel,
                    &state.term_env,
                    &mut AtomScope::top(),
                    &rewritten,
                )
                .map_err(|message| InlineError {
                    line: import.line,
                    step: Some(format!("import {}", import.name)),
                    message: format!("beta import parameter `{}`: {message}", binding.name),
                })?;
                let (expansion, _parents) =
                    normalize_term_eq_traced(&mut state.kernel, bound_term, 10_000).map_err(
                        |message| InlineError {
                            line: import.line,
                            step: Some(format!("import {}", import.name)),
                            message: format!(
                        "beta import parameter `{}`: {message} (failure is not sort-atomic)",
                        binding.name
                    ),
                        },
                    )?;
                let equation = expansion.result();
                let (_, args) = state
                    .kernel
                    .as_app(equation.prop())
                    .expect("normalization returns equality");
                let normal_id = args[1];
                let normal_rpn = state.kernel.rpn(normal_id);
                let normal_expr = parse_term(&normal_rpn).map_err(|err| InlineError {
                    line: import.line,
                    step: Some(format!("import {}", import.name)),
                    message: format!(
                        "beta import parameter `{}`: normalized term cannot be rendered: {err}",
                        binding.name
                    ),
                })?;
                let beta_name = format!("__beta_{}", binding.name);
                if child
                    .module
                    .script
                    .steps
                    .iter()
                    .any(|step| step.name == beta_name)
                    || child
                        .module
                        .script
                        .imports
                        .iter()
                        .any(|nested| nested.name == beta_name)
                {
                    return Err(InlineError {
                        line: import.line,
                        step: Some(format!("import {}", import.name)),
                        message: format!(
                            "beta evidence name `{beta_name}` conflicts with imported theorem"
                        ),
                    });
                }
                let beta_fresh =
                    state.fresh_name(&format!("beta_{}_{}", import.name, binding.name));
                let term_rpn = state.kernel.rpn(bound_term);
                let term_expr = parse_term(&term_rpn).map_err(|err| InlineError {
                    line: import.line,
                    step: Some(format!("import {}", import.name)),
                    message: format!(
                        "beta import parameter `{}`: term cannot be rendered: {err}",
                        binding.name
                    ),
                })?;
                pending_beta.push((beta_fresh.clone(), term_expr));
                beta_evidence.push((beta_name, beta_fresh.clone()));
                state.thm_env.insert(beta_fresh, expansion.result());
                normal_expr
            } else {
                let bound_term = term_text::intern_scoped(
                    &mut state.kernel,
                    &state.term_env,
                    &mut AtomScope::top(),
                    &rewritten,
                )
                .map_err(|message| InlineError {
                    line: import.line,
                    step: Some(format!("import {}", import.name)),
                    message: format!("import parameter `{}`: {message}", binding.name),
                })?;
                let rpn = state.kernel.rpn(bound_term);
                parse_term(&rpn).map_err(|err| InlineError {
                    line: import.line,
                    step: Some(format!("import {}", import.name)),
                    message: format!(
                        "import parameter `{}`: term cannot be rendered: {err}",
                        binding.name
                    ),
                })?
            };
            bindings.insert(binding.name.clone(), replacement);
        }

        for (beta_fresh, term_expr) in pending_beta {
            let call = Call::NormalizeTermEq { term: term_expr };
            state.steps.push((beta_fresh.clone(), call));
            // `state.thm_env` already holds the result of the normalization
            // performed while substituting the binding.
        }

        let mut child_atoms = HashMap::new();
        for atom in &child.module.free_atoms {
            let replacement = match bindings.get(atom) {
                Some(expr) => expr.clone(),
                None => TermExpr::Atom(state.canonical_atom(&child.module.source_digest, atom)),
            };
            child_atoms.insert(atom.clone(), replacement);
        }
        let child_exports =
            flatten_module(state, &child.module, child_atoms, false).map_err(|err| {
                InlineError {
                    line: import.line,
                    step: Some(format!("import {}", import.name)),
                    message: format!("imported proof `{}` failed: {err}", import.path),
                }
            })?;

        let classical_allowed = script.classical || !matches!(script.theory, Theory::Pa);
        if child_exports.uses_classical && !classical_allowed {
            return Err(InlineError {
                line: import.line,
                step: Some(format!("import {}", import.name)),
                message: format!(
                    "imported proof `{}` depends on classical axioms; add `classical` at the top of this file to import it",
                    import.path
                ),
            });
        }
        uses_classical |= child_exports.uses_classical;

        step_map.insert(import.name.clone(), child_exports.final_step.clone());
        for (name, fresh) in &child_exports.steps {
            step_map.insert(format!("{}::{}", import.name, name), fresh.clone());
        }
        for (beta_name, fresh) in beta_evidence {
            step_map.insert(format!("{}::{}", import.name, beta_name), fresh);
        }
        for (name, expr) in &child_exports.terms {
            ref_map.insert(format!("{}::{}", import.name, name), expr.clone());
            exports_terms.insert(format!("{}::{}", import.name, name), expr.clone());
        }
    }

    let (final_step, line) = if let Some(last) = script.steps.last() {
        (local_steps[&last.name].clone(), last.line)
    } else if let Some(last) = script.imports.last() {
        let imported = step_map
            .get(&last.name)
            .cloned()
            .ok_or_else(|| InlineError {
                line: last.line,
                step: Some(format!("import {}", last.name)),
                message: "imported proof has no conclusion".to_owned(),
            })?;
        (imported, last.line)
    } else {
        return Err(InlineError {
            line: 1,
            step: None,
            message: "proof has no steps".to_owned(),
        });
    };

    for step in &script.steps {
        let fresh = local_steps[&step.name].clone();
        let rewritten =
            rewrite_call(&step.call, &atom_map, &ref_map, &step_map, state).map_err(|message| {
                InlineError {
                    line: step.line,
                    step: Some(step.name.clone()),
                    message,
                }
            })?;
        let compact = compact_call(&rewritten, state).map_err(|message| InlineError {
            line: step.line,
            step: Some(step.name.clone()),
            message,
        })?;
        let step_classical = run_step_internal(
            state,
            script.theory,
            script.classical,
            &compact,
            &fresh,
            step.line,
            &step.name,
        )?;
        uses_classical |= step_classical;
        state.steps.push((fresh, compact));
    }

    let check = if let Some(check) = &script.check {
        let rewritten =
            rewrite_expr(&check.expr, &atom_map, &ref_map, state).map_err(|message| {
                InlineError {
                    line: check.line,
                    step: None,
                    message: format!("in `check` directive: {message}"),
                }
            })?;
        let compact = compact_expr(&rewritten, state).map_err(|message| InlineError {
            line: check.line,
            step: None,
            message: format!("in `check` directive: {message}"),
        })?;
        Some(Check {
            expr: compact,
            line: check.line,
        })
    } else {
        None
    };

    let conclusion = state.thm_env.get(&final_step).ok_or_else(|| InlineError {
        line,
        step: Some(final_step.clone()),
        message: "final step has no conclusion".to_owned(),
    })?;
    crate::script::validate_conclusion(
        &mut state.kernel,
        &state.term_env,
        &mut AtomScope::top(),
        *conclusion,
        line,
        state.steps.len(),
        check.as_ref(),
    )
    .map_err(|err| InlineError {
        line: err.line,
        step: err.step,
        message: err.message,
    })?;
    if is_root {
        state.root_check = check;
    }

    Ok(ModuleExports {
        steps: step_map,
        terms: exports_terms,
        final_step,
        uses_classical,
    })
}

fn run_step_internal(
    state: &mut InlineState,
    theory: Theory,
    classical: bool,
    call: &Call,
    fresh_name: &str,
    line: usize,
    original_name: &str,
) -> Result<bool, InlineError> {
    let result = crate::script_executor::run_step(
        &mut state.kernel,
        theory,
        &state.term_env,
        &mut AtomScope::top(),
        &state.thm_env,
        call,
    )
    .map_err(|message| InlineError {
        line,
        step: Some(original_name.to_owned()),
        message,
    })?;
    let parts = result.parts;
    let total = parts.len();
    let mut uses_classical = false;
    for (index, (rule, thm)) in parts.into_iter().enumerate() {
        if is_classical_axiom(&rule) {
            if matches!(theory, Theory::Pa) && !classical {
                return Err(InlineError {
                    line,
                    step: Some(original_name.to_owned()),
                    message: format!(
                        "classical axiom `{rule}` requires `classical` at the top of the file"
                    ),
                });
            }
            uses_classical = true;
        }
        if index + 1 == total {
            state.thm_env.insert(fresh_name.to_owned(), thm);
        }
    }
    Ok(uses_classical)
}

fn rewrite_expr(
    expr: &TermExpr,
    atoms: &HashMap<String, TermExpr>,
    refs: &HashMap<String, TermExpr>,
    state: &mut InlineState,
) -> Result<TermExpr, String> {
    let mut bound = HashMap::new();
    rewrite_term(expr, atoms, refs, state, &mut bound)
}

fn rewrite_term(
    expr: &TermExpr,
    atoms: &HashMap<String, TermExpr>,
    refs: &HashMap<String, TermExpr>,
    state: &mut InlineState,
    bound: &mut HashMap<String, String>,
) -> Result<TermExpr, String> {
    match expr {
        TermExpr::Atom(name) => {
            if let Some(new_name) = bound.get(name) {
                return Ok(TermExpr::Atom(new_name.clone()));
            }
            if let Some(replacement) = atoms.get(name) {
                return Ok(replacement.clone());
            }
            Ok(TermExpr::Atom(name.clone()))
        }
        TermExpr::Ref(name) => refs
            .get(name)
            .cloned()
            .ok_or_else(|| format!("unknown term reference `${name}`")),
        TermExpr::List(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(rewrite_term(item, atoms, refs, state, bound)?);
            }
            Ok(TermExpr::List(out))
        }
        TermExpr::Lambda { param, body } => {
            let fresh = state.fresh_name("bind");
            let previous = bound.insert(param.clone(), fresh.clone());
            let new_body = rewrite_term(body, atoms, refs, state, bound)?;
            match previous {
                Some(old) => {
                    bound.insert(param.clone(), old);
                }
                None => {
                    bound.remove(param);
                }
            }
            Ok(TermExpr::Lambda {
                param: fresh,
                body: Box::new(new_body),
            })
        }
    }
}

fn compact_expr(expr: &TermExpr, state: &mut InlineState) -> Result<TermExpr, String> {
    match expr {
        TermExpr::Atom(_) | TermExpr::Ref(_) => Ok(expr.clone()),
        TermExpr::List(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(compact_expr(item, state)?);
            }
            Ok(TermExpr::List(out))
        }
        TermExpr::Lambda { .. } => {
            let term = term_text::intern_scoped(
                &mut state.kernel,
                &state.term_env,
                &mut AtomScope::top(),
                expr,
            )?;
            let rpn = state.kernel.rpn(term);
            parse_term(&rpn).map_err(|err| format!("cannot render lambda term: {err}"))
        }
    }
}

fn rewrite_call(
    call: &Call,
    atoms: &HashMap<String, TermExpr>,
    refs: &HashMap<String, TermExpr>,
    steps: &HashMap<String, String>,
    state: &mut InlineState,
) -> Result<Call, String> {
    let step = |name: &str| -> Result<String, String> {
        steps
            .get(name)
            .cloned()
            .ok_or_else(|| format!("unknown step reference `@{name}`"))
    };
    let term = |expr: &TermExpr, state: &mut InlineState| rewrite_expr(expr, atoms, refs, state);
    Ok(match call {
        Call::Mp { ante, imp } => Call::Mp {
            ante: step(ante)?,
            imp: step(imp)?,
        },
        Call::Congr { eq, arg } => Call::Congr {
            eq: step(eq)?,
            arg: term(arg, state)?,
        },
        Call::CongrFun { eq, function } => Call::CongrFun {
            eq: step(eq)?,
            function: term(function, state)?,
        },
        Call::Rewrite { eq, target } => Call::Rewrite {
            eq: step(eq)?,
            target: step(target)?,
        },
        Call::RewriteAt { eq, target, path } => Call::RewriteAt {
            eq: step(eq)?,
            target: step(target)?,
            path: path.clone(),
        },
        Call::ForallIntro { thm, pred, param } => Call::ForallIntro {
            thm: step(thm)?,
            pred: term(pred, state)?,
            param: term(param, state)?,
        },
        Call::ExElim {
            pred,
            param,
            conclusion,
            exists,
            body,
        } => Call::ExElim {
            pred: term(pred, state)?,
            param: term(param, state)?,
            conclusion: term(conclusion, state)?,
            exists: step(exists)?,
            body: step(body)?,
        },
        Call::ExistsIntro {
            pred,
            witness,
            proof,
        } => Call::ExistsIntro {
            pred: term(pred, state)?,
            witness: term(witness, state)?,
            proof: step(proof)?,
        },
        Call::AssumeExists { exists, param } => Call::AssumeExists {
            exists: step(exists)?,
            param: term(param, state)?,
        },
        Call::UnfoldExists {
            target,
            exists,
            param,
        } => Call::UnfoldExists {
            target: step(target)?,
            exists: step(exists)?,
            param: term(param, state)?,
        },
        Call::DeductHyp { thm, hypothesis } => Call::DeductHyp {
            thm: step(thm)?,
            hypothesis: step(hypothesis)?,
        },
        Call::ExElimInfer {
            param,
            conclusion,
            exists,
            body,
        } => Call::ExElimInfer {
            param: term(param, state)?,
            conclusion: term(conclusion, state)?,
            exists: step(exists)?,
            body: step(body)?,
        },
        Call::Assume { prop } => Call::Assume {
            prop: term(prop, state)?,
        },
        Call::Deduct { thm, hypothesis } => Call::Deduct {
            thm: step(thm)?,
            hypothesis: term(hypothesis, state)?,
        },
        Call::InstantiateMp { univ, pred, x } => Call::InstantiateMp {
            univ: step(univ)?,
            pred: term(pred, state)?,
            x: term(x, state)?,
        },
        Call::UnfoldPhi { target, f, g, h, x } => Call::UnfoldPhi {
            target: step(target)?,
            f: term(f, state)?,
            g: term(g, state)?,
            h: term(h, state)?,
            x: term(x, state)?,
        },
        Call::UnfoldI { target, x } => Call::UnfoldI {
            target: step(target)?,
            x: term(x, state)?,
        },
        Call::Exfalso {
            falsity,
            proposition,
        } => Call::Exfalso {
            falsity: step(falsity)?,
            proposition: term(proposition, state)?,
        },
        Call::Deduct2 { thm, first, second } => Call::Deduct2 {
            thm: step(thm)?,
            first: term(first, state)?,
            second: term(second, state)?,
        },
        Call::DeductMp {
            premise,
            implication,
            hypothesis,
        } => Call::DeductMp {
            premise: step(premise)?,
            implication: step(implication)?,
            hypothesis: term(hypothesis, state)?,
        },
        Call::RewriteThenMp {
            eq,
            premise,
            implication,
        } => Call::RewriteThenMp {
            eq: step(eq)?,
            premise: step(premise)?,
            implication: step(implication)?,
        },
        Call::NatInd {
            pred,
            base,
            step: step_ref,
        } => Call::NatInd {
            pred: term(pred, state)?,
            base: step(base)?,
            step: step(step_ref)?,
        },
        Call::IffIntro { forward, backward } => Call::IffIntro {
            forward: step(forward)?,
            backward: step(backward)?,
        },
        Call::Weaken { thm, proposition } => Call::Weaken {
            thm: step(thm)?,
            proposition: term(proposition, state)?,
        },
        Call::UnfoldPred { target, pred, arg } => Call::UnfoldPred {
            target: step(target)?,
            pred: term(pred, state)?,
            arg: term(arg, state)?,
        },
        Call::FoldPred { target, pred, arg } => Call::FoldPred {
            target: step(target)?,
            pred: term(pred, state)?,
            arg: term(arg, state)?,
        },
        Call::Generalize { param, thm } => Call::Generalize {
            param: term(param, state)?,
            thm: step(thm)?,
        },
        Call::GeneralizeAs { pred, param, thm } => Call::GeneralizeAs {
            pred: term(pred, state)?,
            param: term(param, state)?,
            thm: step(thm)?,
        },
        Call::Inst { univ, x } => Call::Inst {
            univ: step(univ)?,
            x: term(x, state)?,
        },
        Call::Specialize { thm, args } => Call::Specialize {
            thm: step(thm)?,
            args: args
                .iter()
                .map(|arg| match arg {
                    SpecializeArg::Term(x) => term(x, state).map(SpecializeArg::Term),
                    SpecializeArg::Proof(p) => step(p).map(SpecializeArg::Proof),
                })
                .collect::<Result<_, _>>()?,
        },
        Call::Witness { exists, param } => Call::Witness {
            exists: step(exists)?,
            param: term(param, state)?,
        },
        Call::FinishWitness {
            exists,
            param,
            body,
        } => Call::FinishWitness {
            exists: step(exists)?,
            param: term(param, state)?,
            body: step(body)?,
        },
        Call::Normalize { target } => Call::Normalize {
            target: step(target)?,
        },
        Call::NormalizeTermEq { term: expr } => Call::NormalizeTermEq {
            term: term(expr, state)?,
        },
        Call::Axiom { rule, terms } => {
            let mut out = Vec::with_capacity(terms.len());
            for expr in terms {
                out.push(term(expr, state)?);
            }
            Call::Axiom {
                rule: rule.clone(),
                terms: out,
            }
        }
    })
}

fn compact_call(call: &Call, state: &mut InlineState) -> Result<Call, String> {
    let term = |expr: &TermExpr, state: &mut InlineState| compact_expr(expr, state);
    Ok(match call {
        Call::Mp { ante, imp } => Call::Mp {
            ante: ante.clone(),
            imp: imp.clone(),
        },
        Call::Congr { eq, arg } => Call::Congr {
            eq: eq.clone(),
            arg: term(arg, state)?,
        },
        Call::CongrFun { eq, function } => Call::CongrFun {
            eq: eq.clone(),
            function: term(function, state)?,
        },
        Call::Rewrite { eq, target } => Call::Rewrite {
            eq: eq.clone(),
            target: target.clone(),
        },
        Call::RewriteAt { eq, target, path } => Call::RewriteAt {
            eq: eq.clone(),
            target: target.clone(),
            path: path.clone(),
        },
        Call::ForallIntro { thm, pred, param } => Call::ForallIntro {
            thm: thm.clone(),
            pred: term(pred, state)?,
            param: term(param, state)?,
        },
        Call::ExElim {
            pred,
            param,
            conclusion,
            exists,
            body,
        } => Call::ExElim {
            pred: term(pred, state)?,
            param: term(param, state)?,
            conclusion: term(conclusion, state)?,
            exists: exists.clone(),
            body: body.clone(),
        },
        Call::ExistsIntro {
            pred,
            witness,
            proof,
        } => Call::ExistsIntro {
            pred: term(pred, state)?,
            witness: term(witness, state)?,
            proof: proof.clone(),
        },
        Call::AssumeExists { exists, param } => Call::AssumeExists {
            exists: exists.clone(),
            param: term(param, state)?,
        },
        Call::UnfoldExists {
            target,
            exists,
            param,
        } => Call::UnfoldExists {
            target: target.clone(),
            exists: exists.clone(),
            param: term(param, state)?,
        },
        Call::DeductHyp { thm, hypothesis } => Call::DeductHyp {
            thm: thm.clone(),
            hypothesis: hypothesis.clone(),
        },
        Call::ExElimInfer {
            param,
            conclusion,
            exists,
            body,
        } => Call::ExElimInfer {
            param: term(param, state)?,
            conclusion: term(conclusion, state)?,
            exists: exists.clone(),
            body: body.clone(),
        },
        Call::Assume { prop } => Call::Assume {
            prop: term(prop, state)?,
        },
        Call::Deduct { thm, hypothesis } => Call::Deduct {
            thm: thm.clone(),
            hypothesis: term(hypothesis, state)?,
        },
        Call::InstantiateMp { univ, pred, x } => Call::InstantiateMp {
            univ: univ.clone(),
            pred: term(pred, state)?,
            x: term(x, state)?,
        },
        Call::UnfoldPhi { target, f, g, h, x } => Call::UnfoldPhi {
            target: target.clone(),
            f: term(f, state)?,
            g: term(g, state)?,
            h: term(h, state)?,
            x: term(x, state)?,
        },
        Call::UnfoldI { target, x } => Call::UnfoldI {
            target: target.clone(),
            x: term(x, state)?,
        },
        Call::Exfalso {
            falsity,
            proposition,
        } => Call::Exfalso {
            falsity: falsity.clone(),
            proposition: term(proposition, state)?,
        },
        Call::Deduct2 { thm, first, second } => Call::Deduct2 {
            thm: thm.clone(),
            first: term(first, state)?,
            second: term(second, state)?,
        },
        Call::DeductMp {
            premise,
            implication,
            hypothesis,
        } => Call::DeductMp {
            premise: premise.clone(),
            implication: implication.clone(),
            hypothesis: term(hypothesis, state)?,
        },
        Call::RewriteThenMp {
            eq,
            premise,
            implication,
        } => Call::RewriteThenMp {
            eq: eq.clone(),
            premise: premise.clone(),
            implication: implication.clone(),
        },
        Call::NatInd {
            pred,
            base,
            step: step_ref,
        } => Call::NatInd {
            pred: term(pred, state)?,
            base: base.clone(),
            step: step_ref.clone(),
        },
        Call::IffIntro { forward, backward } => Call::IffIntro {
            forward: forward.clone(),
            backward: backward.clone(),
        },
        Call::Weaken { thm, proposition } => Call::Weaken {
            thm: thm.clone(),
            proposition: term(proposition, state)?,
        },
        Call::UnfoldPred { target, pred, arg } => Call::UnfoldPred {
            target: target.clone(),
            pred: term(pred, state)?,
            arg: term(arg, state)?,
        },
        Call::FoldPred { target, pred, arg } => Call::FoldPred {
            target: target.clone(),
            pred: term(pred, state)?,
            arg: term(arg, state)?,
        },
        Call::Generalize { param, thm } => Call::Generalize {
            param: term(param, state)?,
            thm: thm.clone(),
        },
        Call::GeneralizeAs { pred, param, thm } => Call::GeneralizeAs {
            pred: term(pred, state)?,
            param: term(param, state)?,
            thm: thm.clone(),
        },
        Call::Inst { univ, x } => Call::Inst {
            univ: univ.clone(),
            x: term(x, state)?,
        },
        Call::Specialize { thm, args } => Call::Specialize {
            thm: thm.clone(),
            args: args
                .iter()
                .map(|arg| match arg {
                    SpecializeArg::Term(x) => term(x, state).map(SpecializeArg::Term),
                    SpecializeArg::Proof(p) => Ok(SpecializeArg::Proof(p.clone())),
                })
                .collect::<Result<_, String>>()?,
        },
        Call::Witness { exists, param } => Call::Witness {
            exists: exists.clone(),
            param: term(param, state)?,
        },
        Call::FinishWitness {
            exists,
            param,
            body,
        } => Call::FinishWitness {
            exists: exists.clone(),
            param: term(param, state)?,
            body: body.clone(),
        },
        Call::Normalize { target } => Call::Normalize {
            target: target.clone(),
        },
        Call::NormalizeTermEq { term: expr } => Call::NormalizeTermEq {
            term: term(expr, state)?,
        },
        Call::Axiom { rule, terms } => {
            let mut out = Vec::with_capacity(terms.len());
            for expr in terms {
                out.push(term(expr, state)?);
            }
            Call::Axiom {
                rule: rule.clone(),
                terms: out,
            }
        }
    })
}

fn for_each_call_term<'a>(call: &'a Call, f: &mut dyn FnMut(&'a TermExpr)) {
    match call {
        Call::Mp { .. }
        | Call::Rewrite { .. }
        | Call::RewriteAt { .. }
        | Call::DeductHyp { .. }
        | Call::RewriteThenMp { .. }
        | Call::IffIntro { .. }
        | Call::Normalize { .. } => {}
        Call::Congr { arg, .. } => f(arg),
        Call::CongrFun { function, .. } => f(function),
        Call::ForallIntro { pred, param, .. } => {
            f(pred);
            f(param);
        }
        Call::ExElim {
            pred,
            param,
            conclusion,
            ..
        } => {
            f(pred);
            f(param);
            f(conclusion);
        }
        Call::ExistsIntro { pred, witness, .. } => {
            f(pred);
            f(witness);
        }
        Call::AssumeExists { param, .. } | Call::UnfoldExists { param, .. } => f(param),
        Call::ExElimInfer {
            param, conclusion, ..
        } => {
            f(param);
            f(conclusion);
        }
        Call::Assume { prop } => f(prop),
        Call::Deduct { hypothesis, .. } | Call::DeductMp { hypothesis, .. } => f(hypothesis),
        Call::InstantiateMp { pred, x, .. } => {
            f(pred);
            f(x);
        }
        Call::UnfoldPhi { f: ff, g, h, x, .. } => {
            f(ff);
            f(g);
            f(h);
            f(x);
        }
        Call::UnfoldI { x, .. } => f(x),
        Call::Exfalso { proposition, .. } => f(proposition),
        Call::Deduct2 { first, second, .. } => {
            f(first);
            f(second);
        }
        Call::NatInd { pred, .. } => f(pred),
        Call::Weaken { proposition, .. } => f(proposition),
        Call::UnfoldPred { pred, arg, .. } | Call::FoldPred { pred, arg, .. } => {
            f(pred);
            f(arg);
        }
        Call::Generalize { param, .. } => f(param),
        Call::GeneralizeAs { pred, param, .. } => {
            f(pred);
            f(param);
        }
        Call::Inst { x, .. } => f(x),
        Call::Specialize { args, .. } => {
            for arg in args {
                if let SpecializeArg::Term(x) = arg {
                    f(x);
                }
            }
        }
        Call::Witness { param, .. } | Call::FinishWitness { param, .. } => f(param),
        Call::NormalizeTermEq { term } => f(term),
        Call::Axiom { terms, .. } => {
            for expr in terms {
                f(expr);
            }
        }
    }
}

fn render_output(
    state: &InlineState,
    theory: Theory,
    explicit_theory: bool,
    classical: bool,
) -> String {
    let mut out = String::new();
    if explicit_theory {
        out.push_str(&format!(
            "theory {}\n",
            theory_name(theory).to_ascii_lowercase()
        ));
    }
    if classical {
        out.push_str("classical\n");
    }
    for def in &state.terms {
        if def.private {
            out.push_str("private ");
        }
        out.push_str(&format!("term {} = {}\n", def.name, def.expr));
    }
    for (name, call) in &state.steps {
        out.push_str(&format!("{} = {}\n", name, render_call(call)));
    }
    if let Some(check) = &state.root_check {
        out.push_str(&format!("check {}\n", check.expr));
    }
    out
}

fn render_call(call: &Call) -> String {
    match call {
        Call::Mp { ante, imp } => format!("mp(@{ante}, @{imp})"),
        Call::Congr { eq, arg } => format!("congr(@{eq}, {arg})"),
        Call::CongrFun { eq, function } => format!("congr_fun(@{eq}, {function})"),
        Call::Rewrite { eq, target } => format!("rewrite(@{eq}, @{target})"),
        Call::RewriteAt { eq, target, path } => {
            let path = path
                .iter()
                .map(u32::to_string)
                .collect::<Vec<_>>()
                .join(" ");
            format!("rewrite_at(@{eq}, @{target}, ({path}))")
        }
        Call::ForallIntro { thm, pred, param } => {
            format!("forall_intro({pred}, {param}, @{thm})")
        }
        Call::ExElim {
            pred,
            param,
            conclusion,
            exists,
            body,
        } => format!("ex_elim({pred}, {param}, {conclusion}, @{exists}, @{body})"),
        Call::ExistsIntro {
            pred,
            witness,
            proof,
        } => format!("exists_intro({pred}, {witness}, @{proof})"),
        Call::AssumeExists { exists, param } => format!("assume_exists(@{exists}, {param})"),
        Call::UnfoldExists {
            target,
            exists,
            param,
        } => format!("unfold_exists(@{target}, @{exists}, {param})"),
        Call::DeductHyp { thm, hypothesis } => format!("deduct_hyp(@{thm}, @{hypothesis})"),
        Call::ExElimInfer {
            param,
            conclusion,
            exists,
            body,
        } => format!("ex_elim_infer({param}, {conclusion}, @{exists}, @{body})"),
        Call::Assume { prop } => format!("assume({prop})"),
        Call::Deduct { thm, hypothesis } => format!("deduct(@{thm}, {hypothesis})"),
        Call::InstantiateMp { univ, pred, x } => {
            format!("instantiate_mp(@{univ}, {pred}, {x})")
        }
        Call::UnfoldPhi { target, f, g, h, x } => {
            format!("unfold_phi(@{target}, {f}, {g}, {h}, {x})")
        }
        Call::UnfoldI { target, x } => format!("unfold_i(@{target}, {x})"),
        Call::Exfalso {
            falsity,
            proposition,
        } => format!("exfalso(@{falsity}, {proposition})"),
        Call::Deduct2 { thm, first, second } => {
            format!("deduct2(@{thm}, {first}, {second})")
        }
        Call::DeductMp {
            premise,
            implication,
            hypothesis,
        } => format!("deduct_mp(@{premise}, @{implication}, {hypothesis})"),
        Call::RewriteThenMp {
            eq,
            premise,
            implication,
        } => format!("rewrite_then_mp(@{eq}, @{premise}, @{implication})"),
        Call::NatInd { pred, base, step } => {
            format!("nat_ind({pred}, @{base}, @{step})")
        }
        Call::IffIntro { forward, backward } => {
            format!("iff_intro(@{forward}, @{backward})")
        }
        Call::Weaken { thm, proposition } => format!("weaken(@{thm}, {proposition})"),
        Call::UnfoldPred { target, pred, arg } => {
            format!("unfold_pred(@{target}, {pred}, {arg})")
        }
        Call::FoldPred { target, pred, arg } => {
            format!("fold_pred(@{target}, {pred}, {arg})")
        }
        Call::Generalize { param, thm } => format!("generalize({param}, @{thm})"),
        Call::GeneralizeAs { pred, param, thm } => {
            format!("generalize_as({pred}, {param}, @{thm})")
        }
        Call::Inst { univ, x } => format!("inst(@{univ}, {x})"),
        Call::Specialize { thm, args } => {
            let args = args
                .iter()
                .map(|arg| match arg {
                    SpecializeArg::Term(x) => x.to_string(),
                    SpecializeArg::Proof(p) => format!("@{p}"),
                })
                .collect::<Vec<_>>()
                .join(", ");
            format!("specialize(@{thm}, {args})")
        }
        Call::Witness { exists, param } => format!("witness(@{exists}, {param})"),
        Call::FinishWitness {
            exists,
            param,
            body,
        } => format!("finish_witness(@{exists}, {param}, @{body})"),
        Call::Normalize { target } => format!("normalize(@{target})"),
        Call::NormalizeTermEq { term } => format!("normalize_term_eq({term})"),
        Call::Axiom { rule, terms } => {
            let args = terms
                .iter()
                .map(|term| term.to_string())
                .collect::<Vec<_>>()
                .join(", ");
            format!("{rule}({args})")
        }
    }
}
