//! Session-local cache and state models for deterministic source replay.

use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use zeta_core::{TermId, Theory, Thm};

use crate::execution::{ExecutedStep, ProofDag};
use crate::script_ast::Script;
use crate::script_call::ParseError;

pub(super) const MAX_IMPORT_DEPTH: usize = 32;

/// Everything one script file produces during replay.
#[derive(Debug, Clone)]
pub(super) struct RunResult {
    pub(super) steps: Vec<ExecutedStep>,
    pub(super) conclusion: Thm,
    pub(super) thms: HashMap<String, Thm>,
    pub(super) terms: HashMap<String, TermId>,
    pub(super) atoms: HashMap<String, TermId>,
    pub(super) uses_classical: bool,
    pub(super) proof_dag: Option<ProofDag>,
    /// Conservative, stable-sorted axiom dependency list.
    pub(super) used_axioms: Vec<String>,
}

/// The canonical parameter namespace one elaboration runs in.
#[derive(Clone, Copy)]
pub(super) struct World<'a> {
    pub(super) key: &'a str,
    pub(super) tag: &'a str,
}

#[derive(Debug, PartialEq, Eq, Hash)]
struct ImportKey {
    path: PathBuf,
    digest: u64,
    bindings: Vec<(String, TermId)>,
    /// Theory declared by the imported source file.
    declared_theory: u8,
    /// Theory of the importing source file (its effective permission).
    caller_theory: u8,
    /// Whether the importing source file allows classical reasoning.
    classical_allowed: bool,
}

fn theory_tag(theory: Theory) -> u8 {
    match theory {
        Theory::Pa => 0,
        Theory::Zf => 1,
        Theory::Zfc => 2,
    }
}

/// Theory and permission context for one import cache lookup or insertion.
#[derive(Debug, Clone, Copy)]
pub(super) struct ImportContext {
    pub(super) declared_theory: Theory,
    pub(super) caller_theory: Theory,
    pub(super) classical_allowed: bool,
}

#[derive(Debug, Clone)]
struct CachedImport {
    source: String,
    result: RunResult,
}

#[derive(Default)]
pub(super) struct ReplayCache {
    // Only syntax survives a frame. Compare complete source, not a digest.
    parsed: HashMap<String, Arc<Script>>,
    entries: HashMap<ImportKey, CachedImport>,
}

impl ReplayCache {
    pub(super) fn len(&self) -> usize {
        self.parsed.len()
    }

    pub(super) fn parse(&mut self, source: &str) -> Result<Arc<Script>, ParseError> {
        if let Some(script) = self.parsed.get(source) {
            return Ok(Arc::clone(script));
        }
        let script = Arc::new(crate::script_parser::parse_script(source)?);
        self.parsed.insert(source.to_owned(), Arc::clone(&script));
        Ok(script)
    }

    pub(super) fn end_frame(&mut self) {
        // RunResult depends on the sort constraints about to be rolled back.
        self.entries.clear();
    }

    pub(super) fn get(
        &self,
        path: &Path,
        source: &str,
        bindings: &[(String, TermId)],
        context: ImportContext,
    ) -> Option<RunResult> {
        let key = Self::key(
            path,
            source,
            bindings,
            context.declared_theory,
            context.caller_theory,
            context.classical_allowed,
        );
        self.entries
            .get(&key)
            .and_then(|cached| (cached.source == source).then(|| cached.result.clone()))
    }

    pub(super) fn insert(
        &mut self,
        path: &Path,
        source: String,
        bindings: &[(String, TermId)],
        context: ImportContext,
        result: RunResult,
    ) {
        let key = Self::key(
            path,
            &source,
            bindings,
            context.declared_theory,
            context.caller_theory,
            context.classical_allowed,
        );
        self.entries.insert(key, CachedImport { source, result });
    }

    pub(super) fn module_key(source: &str) -> String {
        format!("{:016x}", source_digest(source))
    }

    fn key(
        path: &Path,
        source: &str,
        bindings: &[(String, TermId)],
        declared_theory: Theory,
        caller_theory: Theory,
        classical_allowed: bool,
    ) -> ImportKey {
        let mut bindings = bindings.to_vec();
        bindings.sort_by(|left, right| left.0.cmp(&right.0));
        ImportKey {
            path: path.to_path_buf(),
            digest: source_digest(source),
            bindings,
            declared_theory: theory_tag(declared_theory),
            caller_theory: theory_tag(caller_theory),
            classical_allowed,
        }
    }
}

fn source_digest(source: &str) -> u64 {
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    source.hash(&mut hasher);
    hasher.finish()
}
