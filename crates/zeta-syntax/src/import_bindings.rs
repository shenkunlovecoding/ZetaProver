//! Elaborates caller-side parameter bindings for a theorem import.

use std::collections::HashMap;

use zeta_core::{Kernel, TermId};

use crate::macros::{self, Expansion};
use crate::script_ast::ImportDef;
use crate::term_text::{self, AtomScope};

pub(super) struct PreparedBindings {
    pub(super) terms: Vec<(String, TermId)>,
    pub(super) beta_proofs: Vec<(String, Expansion, Vec<Vec<usize>>)>,
}

pub(super) fn prepare(
    import: &ImportDef,
    kernel: &mut Kernel,
    term_env: &HashMap<String, TermId>,
    scope: &mut AtomScope,
) -> Result<PreparedBindings, String> {
    let mut terms = Vec::with_capacity(import.bindings.len());
    let mut beta_proofs = Vec::new();

    for binding in &import.bindings {
        if kernel.is_constant_name(&binding.name) {
            return Err(format!(
                "cannot bind the reserved constant `{}`; only free parameters of the imported proof may be bound",
                binding.name
            ));
        }
        let term = term_text::intern_scoped(kernel, term_env, scope, &binding.expr)
            .map_err(|message| format!("import parameter `{}`: {message}", binding.name))?;
        let term = if binding.beta {
            let (expansion, parents) = macros::normalize_term_eq_traced(kernel, term, 10_000)
                .map_err(|message| {
                    format!(
                        "beta import parameter `{}`: {message} (failure is not sort-atomic)",
                        binding.name
                    )
                })?;
            let equation = expansion.result();
            let (_, args) = kernel
                .as_app(equation.prop())
                .expect("normalization returns equality");
            beta_proofs.push((format!("__beta_{}", binding.name), expansion, parents));
            args[1]
        } else {
            term
        };
        terms.push((binding.name.clone(), term));
    }

    Ok(PreparedBindings { terms, beta_proofs })
}
