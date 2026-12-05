//! Session-local cache and state models for deterministic source replay.

use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};

use zeta_core::{TermId, Thm};

use crate::execution::{ExecutedStep, ProofDag};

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
}

#[derive(Debug, Clone)]
struct CachedImport {
    source: String,
    result: RunResult,
}

#[derive(Default)]
pub(super) struct ReplayCache {
    entries: HashMap<ImportKey, CachedImport>,
}

impl ReplayCache {
    pub(super) fn len(&self) -> usize {
        self.entries.len()
    }

    pub(super) fn get(
        &self,
        path: &Path,
        source: &str,
        bindings: &[(String, TermId)],
    ) -> Option<RunResult> {
        let key = Self::key(path, source, bindings);
        self.entries
            .get(&key)
            .and_then(|cached| (cached.source == source).then(|| cached.result.clone()))
    }

    pub(super) fn insert(
        &mut self,
        path: &Path,
        source: String,
        bindings: &[(String, TermId)],
        result: RunResult,
    ) {
        let key = Self::key(path, &source, bindings);
        self.entries.insert(key, CachedImport { source, result });
    }

    pub(super) fn module_key(source: &str) -> String {
        format!("{:016x}", source_digest(source))
    }

    fn key(path: &Path, source: &str, bindings: &[(String, TermId)]) -> ImportKey {
        let mut bindings = bindings.to_vec();
        bindings.sort_by(|left, right| left.0.cmp(&right.0));
        ImportKey {
            path: path.to_path_buf(),
            digest: source_digest(source),
            bindings,
        }
    }
}

fn source_digest(source: &str) -> u64 {
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    source.hash(&mut hasher);
    hasher.finish()
}
