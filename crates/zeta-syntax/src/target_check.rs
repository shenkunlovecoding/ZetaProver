//! Checks a script's expected conclusion against the proved proposition.

use std::collections::{HashMap, HashSet};

use zeta_core::{Kernel, TermId};

use crate::macros;

/// Compare check targets after opening corresponding quantifiers at the same
/// fresh parameter. Structurally matching applications are compared recursively;
/// a local combinator normal-form comparison is used only when a subtree shape
/// differs. Free-parameter identity must match before any conversion fallback.
pub(super) fn equivalent(kernel: &mut Kernel, expected: TermId, proved: TermId) -> bool {
    if free_parameter_atoms(kernel, expected) != free_parameter_atoms(kernel, proved) {
        return false;
    }
    let mut pending = vec![(expected, proved)];
    let mut normal_forms = HashMap::new();
    while let Some((left, right)) = pending.pop() {
        if left == right {
            continue;
        }
        let left_app = kernel
            .as_app(left)
            .map(|(head, args)| (head, args.to_vec()));
        let right_app = kernel
            .as_app(right)
            .map(|(head, args)| (head, args.to_vec()));
        match (left_app, right_app) {
            (Some((left_head, left_args)), Some((right_head, right_args)))
                if left_head == right_head && left_args.len() == right_args.len() =>
            {
                if left_args.len() == 1 && matches!(kernel.atom_name(left_head), "∀" | "∃") {
                    let probe = kernel.fresh_atom("__check_probe");
                    let Ok(left_body) = macros::normal_form(kernel, left_args[0], probe) else {
                        return false;
                    };
                    let Ok(right_body) = macros::normal_form(kernel, right_args[0], probe) else {
                        return false;
                    };
                    pending.push((left_body, right_body));
                } else {
                    pending.extend(left_args.into_iter().zip(right_args));
                }
            }
            _ => {
                let left_normal = if let Some(normal) = normal_forms.get(&left) {
                    *normal
                } else {
                    let normal = normal_form_term(kernel, left);
                    normal_forms.insert(left, normal);
                    normal
                };
                let right_normal = if let Some(normal) = normal_forms.get(&right) {
                    *normal
                } else {
                    let normal = normal_form_term(kernel, right);
                    normal_forms.insert(right, normal);
                    normal
                };
                match (left_normal, right_normal) {
                    (Some(left), Some(right)) if left == right => {}
                    _ => return false,
                }
            }
        }
    }
    true
}

fn normal_form_term(kernel: &mut Kernel, term: TermId) -> Option<TermId> {
    let Some((head, args)) = kernel.as_app(term) else {
        return Some(term);
    };
    let args = args.to_vec();
    let (last, prefix) = args.split_last()?;
    let head = kernel.atom_term(head);
    let function = if prefix.is_empty() {
        head
    } else {
        kernel.app(head, prefix)
    };
    macros::normal_form(kernel, function, *last).ok()
}

fn free_parameter_atoms(kernel: &mut Kernel, term: TermId) -> HashSet<TermId> {
    let c = kernel.consts();
    let constants = [
        c.falsity, c.zero, c.succ, c.plus, c.mul, c.eq, c.imp, c.forall, c.exists, c.le, c.lt,
        c.sub, c.or, c.and, c.natp, c.comb_i, c.comb_k, c.comb_b, c.comb_c, c.comb_s, c.comb_phi,
    ]
    .into_iter()
    .collect::<HashSet<_>>();
    let mut parameters = HashSet::new();
    let mut pending = vec![term];
    while let Some(current) = pending.pop() {
        if let Some(atom) = kernel.as_atom(current) {
            let atom_term = kernel.atom_term(atom);
            if !constants.contains(&atom_term) {
                parameters.insert(atom_term);
            }
            continue;
        }
        if let Some((head, args)) = kernel.as_app(current) {
            let args = args.to_vec();
            let head = kernel.atom_term(head);
            if !constants.contains(&head) {
                parameters.insert(head);
            }
            pending.extend(args);
        }
    }
    parameters
}
