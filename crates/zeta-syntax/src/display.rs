//! Human-readable display of kernel terms.
//!
//! Display is a convenience layer only.  It never feeds back into the kernel;
//! canonical RPN remains the authoritative serialisation.
//!
//! Ordinary terms are printed structurally.  Quantified predicates are
//! *interpreted*: the renderer applies the body to a fresh display variable and
//! evaluates the combinator equations `I`, `K`, `B`, `C`, `S`, `Φ`, so
//!
//! ```text
//! (∀ (→ natp (= (+ 0 C) I Φ) Φ))
//!     displays as
//! ∀n. (natp(n) → ((n + 0) = n))
//! (∃ (C = 0))
//!     displays as
//! ∃n. (n = 0)
//! ```
//!
//! The interpretation proves nothing; it is bounded, and if the budget is
//! exhausted the renderer falls back to canonical RPN.

use zeta_core::{Kernel, TermId, Theory};

/// Renders a term with conventional notation and a readable binder.
///
/// Examples: `((0 + 0) = 0)`, `∀n. (natp(n) → ((n + 0) = n))`.
pub fn pretty(kernel: &Kernel, term: TermId) -> String {
    // Node budgets do not bound call-stack depth. Inspect iteratively before
    // constructing the recursive display-only view (including its Drop).
    if !within_view_limits(kernel, term) {
        return structural(kernel, term);
    }
    let mut budget = Budget::new();
    let theory = kernel.theory();
    match view(kernel, term, &mut budget) {
        Some(value) => render(&value, &mut Budget::new(), theory),
        None => kernel.rpn(term),
    }
}

/// Keep recursive view construction, cloning and interpretation shallow.
fn within_view_limits(kernel: &Kernel, term: TermId) -> bool {
    let mut pending = vec![(term, 0usize)];
    let mut nodes = 0;
    while let Some((term, depth)) = pending.pop() {
        nodes += 1;
        if depth > 128 || nodes > 20_000 {
            return false;
        }
        if let Some((_, args)) = kernel.as_app(term) {
            pending.extend(args.iter().map(|arg| (*arg, depth + 1)));
        }
    }
    true
}

/// Structural notation without recursive calls or owned recursive values.
/// Deep quantifiers stay as applications rather than interpreting a predicate.
fn structural(kernel: &Kernel, term: TermId) -> String {
    enum Task<'a> {
        Term(TermId),
        Text(&'a str),
    }
    let mut pending = vec![Task::Term(term)];
    let mut out = String::new();
    while let Some(task) = pending.pop() {
        let term = match task {
            Task::Text(text) => {
                out.push_str(text);
                continue;
            }
            Task::Term(term) => term,
        };
        let Some((head, args)) = kernel.as_app(term) else {
            out.push_str(kernel.atom_name_of(term).expect("atomic term"));
            continue;
        };
        let head = kernel.atom_name(head);
        if head == "→" && args.len() == 2 && args[1] == kernel.consts().falsity {
            out.push('¬');
            pending.push(Task::Term(args[0]));
        } else if matches!(
            head,
            "=" | "∈" | "→" | "+" | "*" | "≤" | "<" | "-" | "∨" | "∧"
        ) && args.len() == 2
        {
            out.push('(');
            pending.push(Task::Text(")"));
            pending.push(Task::Term(args[1]));
            pending.push(Task::Text(" "));
            pending.push(Task::Text(head));
            pending.push(Task::Text(" "));
            pending.push(Task::Term(args[0]));
        } else {
            out.push_str(head);
            out.push('(');
            pending.push(Task::Text(")"));
            for (index, arg) in args.iter().enumerate().rev() {
                pending.push(Task::Term(*arg));
                if index > 0 {
                    pending.push(Task::Text(", "));
                }
            }
        }
    }
    out
}

/// A display-only view of a term.
#[derive(Clone, Debug)]
enum View {
    Atom(String),
    App(String, Vec<View>),
}

struct Budget {
    nodes: usize,
    reductions: usize,
}

impl Budget {
    fn new() -> Self {
        Self {
            nodes: 20_000,
            reductions: 4_000,
        }
    }
}

/// Builds a structural view without evaluating any combinator.
fn view(kernel: &Kernel, term: TermId, budget: &mut Budget) -> Option<View> {
    budget.nodes = budget.nodes.checked_sub(1)?;
    let Some((head, args)) = kernel.as_app(term) else {
        return Some(View::Atom(kernel.atom_name_of(term)?.to_owned()));
    };
    let head = kernel.atom_name(head).to_owned();
    let mut values = Vec::with_capacity(args.len());
    for arg in args {
        values.push(view(kernel, *arg, budget)?);
    }
    Some(View::App(head, values))
}

/// Evaluates combinator head-redexes everywhere in a view.
fn normalize(value: View, budget: &mut Budget) -> Option<View> {
    match value {
        View::Atom(name) => Some(View::Atom(name)),
        View::App(head, args) => {
            let mut values = Vec::with_capacity(args.len());
            for arg in args {
                values.push(normalize(arg, budget)?);
            }
            normalize_app(head, values, budget)
        }
    }
}

/// Applies a view to arguments, flattening application spines.
fn apply(function: View, args: Vec<View>, budget: &mut Budget) -> Option<View> {
    if args.is_empty() {
        return Some(function);
    }
    match function {
        View::Atom(head) => normalize_app(head, args, budget),
        View::App(head, mut spine) => {
            spine.extend(args);
            normalize_app(head, spine, budget)
        }
    }
}

/// Reduces one combinator redex at the head, if there is one.
fn normalize_app(head: String, args: Vec<View>, budget: &mut Budget) -> Option<View> {
    budget.reductions = budget.reductions.checked_sub(1)?;
    match head.as_str() {
        "I" if !args.is_empty() => {
            let mut rest = args;
            let x = rest.remove(0);
            apply(x, rest, budget)
        }
        "K" if args.len() >= 2 => {
            let x = args[0].clone();
            apply(x, args[2..].to_vec(), budget)
        }
        "B" if args.len() >= 3 => {
            let f = args[0].clone();
            let g = args[1].clone();
            let x = args[2].clone();
            let gx = apply(g, vec![x], budget)?;
            let fgx = apply(f, vec![gx], budget)?;
            apply(fgx, args[3..].to_vec(), budget)
        }
        "C" if args.len() >= 3 => {
            let f = args[0].clone();
            let x = args[1].clone();
            let y = args[2].clone();
            let fy = apply(f, vec![y], budget)?;
            let fyx = apply(fy, vec![x], budget)?;
            apply(fyx, args[3..].to_vec(), budget)
        }
        "S" if args.len() >= 3 => {
            let x = args[2].clone();
            let fx = apply(args[0].clone(), vec![x.clone()], budget)?;
            let gx = apply(args[1].clone(), vec![x], budget)?;
            let body = apply(fx, vec![gx], budget)?;
            apply(body, args[3..].to_vec(), budget)
        }
        "Φ" if args.len() >= 4 => {
            let f = args[0].clone();
            let g = args[1].clone();
            let h = args[2].clone();
            let x = args[3].clone();
            let gx = apply(g, vec![x.clone()], budget)?;
            let hx = apply(h, vec![x], budget)?;
            let body = apply(f, vec![gx, hx], budget)?;
            apply(body, args[4..].to_vec(), budget)
        }
        _ => Some(View::App(head, args)),
    }
}

fn render(value: &View, budget: &mut Budget, theory: Theory) -> String {
    match value {
        View::Atom(name) => name.clone(),
        View::App(head, args) => match (head.as_str(), args.len()) {
            ("=", 2) => format!(
                "({} = {})",
                render(&args[0], budget, theory),
                render(&args[1], budget, theory)
            ),
            ("∈", 2) => format!(
                "({} ∈ {})",
                render(&args[0], budget, theory),
                render(&args[1], budget, theory)
            ),
            ("→", 2) if matches!(&args[1], View::Atom(name) if name == "False") => {
                format!("¬{}", render(&args[0], budget, theory))
            }
            ("→", 2) => format!(
                "({} → {})",
                render(&args[0], budget, theory),
                render(&args[1], budget, theory)
            ),
            ("+", 2) => format!(
                "({} + {})",
                render(&args[0], budget, theory),
                render(&args[1], budget, theory)
            ),
            ("*", 2) => format!(
                "({} * {})",
                render(&args[0], budget, theory),
                render(&args[1], budget, theory)
            ),
            ("≤", 2) => format!(
                "({} ≤ {})",
                render(&args[0], budget, theory),
                render(&args[1], budget, theory)
            ),
            ("<", 2) => format!(
                "({} < {})",
                render(&args[0], budget, theory),
                render(&args[1], budget, theory)
            ),
            ("-", 2) => format!(
                "({} - {})",
                render(&args[0], budget, theory),
                render(&args[1], budget, theory)
            ),
            ("∨", 2) => format!(
                "({} ∨ {})",
                render(&args[0], budget, theory),
                render(&args[1], budget, theory)
            ),
            ("∧", 2) => format!(
                "({} ∧ {})",
                render(&args[0], budget, theory),
                render(&args[1], budget, theory)
            ),
            ("∀", 1) => render_quantifier("∀", &args[0], budget, theory),
            ("∃", 1) => render_quantifier("∃", &args[0], budget, theory),
            _ => {
                let mut out = head.clone();
                if !args.is_empty() {
                    out.push('(');
                    for (index, arg) in args.iter().enumerate() {
                        if index > 0 {
                            out.push_str(", ");
                        }
                        out.push_str(&render(arg, budget, theory));
                    }
                    out.push(')');
                }
                out
            }
        },
    }
}

fn render_quantifier(symbol: &str, body: &View, budget: &mut Budget, theory: Theory) -> String {
    let variable = fresh_variable(body, theory);
    let mut normalize_budget = Budget::new();
    let normalized = normalize(body.clone(), &mut normalize_budget);
    let display_budget = &mut Budget::new();
    match normalized
        .and_then(|body| apply(body, vec![View::Atom(variable.clone())], display_budget))
    {
        Some(instance) => format!("{symbol}{variable}. {}", render(&instance, budget, theory)),
        None => format!("{symbol} {}", render(body, budget, theory)),
    }
}

fn occurs_atom(value: &View, name: &str) -> bool {
    match value {
        View::Atom(atom) => atom == name,
        View::App(head, args) => head == name || args.iter().any(|arg| occurs_atom(arg, name)),
    }
}

fn fresh_variable(body: &View, theory: Theory) -> String {
    let (candidates, prefix): (&[&str], &str) = if matches!(theory, Theory::Pa) {
        (&["n", "m", "k", "i", "j"], "n")
    } else {
        (&["x", "y", "z", "w"], "x")
    };
    for candidate in candidates {
        if !occurs_atom(body, candidate) {
            return (*candidate).to_owned();
        }
    }
    let mut index = 0usize;
    loop {
        let candidate = format!("{prefix}{index}");
        if !occurs_atom(body, &candidate) {
            return candidate;
        }
        index += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zeta_core::Kernel;

    #[test]
    fn displays_arithmetic() {
        let mut k = Kernel::new();
        let c = k.consts();
        let sum = k.app(c.plus, &[c.zero, c.zero]);
        let prop = k.app(c.eq, &[sum, c.zero]);
        assert_eq!(pretty(&k, prop), "((0 + 0) = 0)");
    }

    #[test]
    fn displays_forall_and_predicates() {
        let mut k = Kernel::new();
        let c = k.consts();
        let p = k.plus_zero_pred();
        let prop = k.app(c.forall, &[p]);
        assert_eq!(pretty(&k, prop), "∀n. (natp(n) → ((n + 0) = n))");
    }

    #[test]
    fn displays_the_identity_predicate() {
        let mut k = Kernel::new();
        let c = k.consts();
        let p = k.app(c.comb_phi, &[c.imp, c.natp, c.natp]);
        let prop = k.app(c.forall, &[p]);
        assert_eq!(pretty(&k, prop), "∀n. (natp(n) → natp(n))");
    }

    #[test]
    fn keeps_combinator_terms_structural_outside_a_binder() {
        let mut k = Kernel::new();
        let c = k.consts();
        let x = k.atom("x");
        let term = k.app(c.comb_phi, &[c.imp, c.natp, c.natp, x]);
        assert_eq!(pretty(&k, term), "Φ(→, natp, natp, x)");
    }

    #[test]
    fn renders_deep_terms_without_unbounded_normalisation() {
        let mut k = Kernel::new();
        let c = k.consts();
        // A deeply self-applied I chain: I (I (I ... 0)).
        let mut term = c.zero;
        for _ in 0..2_000 {
            term = k.app(c.comb_i, &[term]);
        }
        let rendered = pretty(&k, term);
        assert_eq!(
            rendered,
            format!("{}0{}", "I(".repeat(2_000), ")".repeat(2_000))
        );
        let quantified = k.app(c.forall, &[term]);
        assert_eq!(pretty(&k, quantified), format!("∀({rendered})"));
    }

    #[test]
    fn displays_existential_and_order_relations() {
        let mut k = Kernel::new();
        let c = k.consts();
        let p = k.app(c.comb_c, &[c.eq, c.zero]);
        let ex = k.app(c.exists, &[p]);
        assert_eq!(pretty(&k, ex), "∃n. (n = 0)");
        let le = k.app(c.le, &[c.zero, c.zero]);
        assert_eq!(pretty(&k, le), "(0 ≤ 0)");
        let lt = k.app(c.lt, &[c.zero, c.zero]);
        assert_eq!(pretty(&k, lt), "(0 < 0)");
    }

    #[test]
    fn iterative_structural_notation_matches_ordinary_rendering() {
        let mut k = Kernel::new();
        let c = k.consts();
        let sum = k.app(c.plus, &[c.zero, c.zero]);
        let eq = k.app(c.eq, &[sum, c.zero]);
        let not_eq = k.app(c.imp, &[eq, c.falsity]);
        let applied = k.app(c.comb_phi, &[c.imp, c.natp, c.natp, c.zero]);
        for term in [c.zero, sum, eq, not_eq, applied] {
            assert_eq!(structural(&k, term), pretty(&k, term));
        }
    }

    #[test]
    fn renders_membership_in_view_and_structural_rendering() {
        let mut k = Kernel::with_theory(Theory::Zf);
        let c = k.consts();
        let x = k.atom("x");
        let a = k.atom("a");
        let mem = k.app(c.mem, &[x, a]);
        let eq = k.app(c.eq, &[mem, mem]);
        assert_eq!(pretty(&k, eq), "((x ∈ a) = (x ∈ a))");
        assert_eq!(structural(&k, eq), "((x ∈ a) = (x ∈ a))");
    }
}
