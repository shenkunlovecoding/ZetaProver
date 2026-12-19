//! Term surface syntax and interning.
//!
//! The canonical textual form is **RPN with the operator last**:
//!
//! ```text
//! (0 0 +)             0 + 0
//! ((0 0 +) 0 =)       (0 + 0) = 0
//! (→ natp A Φ)        Φ → natp A
//! ```
//!
//! A list `(t1 ... tn)` denotes `tn(t1, ..., t_{n-1})`.  A one-element list is
//! the identity, `(x)` = `x`.  Atoms may be any non-delimiter token, including
//! Unicode symbols such as `→`, `∀` and `Φ`.
//!
//! `$name` refers to a previously defined `term` in a proof script.  This module
//! is untrusted: it only builds terms, it cannot build theorems.
//!
//! Surface sugar is zero-cost and lives only here: `¬` elaborates to its
//! definition, `(a b ≥)` / `(a b >)` flip to the primitive `≤` / `<`, and
//! `↔` elaborates to `=`.  None of `≥`, `>` or `↔` is a kernel constant.

use std::collections::HashMap;
use std::fmt;

use zeta_core::{Kernel, TermId};

/// A parsed term expression, possibly containing named references.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TermExpr {
    /// A literal atom, e.g. `0`, `+`, `Φ`.
    Atom(String),
    /// A reference to a named term definition (`$name`).
    Ref(String),
    /// An application list; the **last** element is the head/operator.
    List(Vec<TermExpr>),
    /// A lambda abstraction `λx. body`, elaborated by bracket abstraction.
    Lambda {
        /// The bound variable name.
        param: String,
        /// The body expression.
        body: Box<TermExpr>,
    },
}

impl TermExpr {
    /// Convenience constructor for `head(args...)`.
    pub fn app(args: Vec<TermExpr>, head: TermExpr) -> Self {
        let mut items = args;
        items.push(head);
        TermExpr::List(items)
    }
}

impl fmt::Display for TermExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        render_into(self, f)
    }
}

fn render_into(expr: &TermExpr, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match expr {
        TermExpr::Atom(name) => f.write_str(name),
        TermExpr::Ref(name) => write!(f, "${name}"),
        TermExpr::List(items) => {
            f.write_str("(")?;
            for (index, item) in items.iter().enumerate() {
                if index > 0 {
                    f.write_str(" ")?;
                }
                render_into(item, f)?;
            }
            f.write_str(")")
        }
        TermExpr::Lambda { param, body } => {
            write!(f, "λ{param}. ")?;
            render_into(body, f)
        }
    }
}

/// A failure while parsing a term expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TermParseError {
    /// One-based character offset.
    pub column: usize,
    /// Explanation.
    pub message: String,
}

impl fmt::Display for TermParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "term parse error at column {}: {}",
            self.column, self.message
        )
    }
}

impl std::error::Error for TermParseError {}

const MAX_DEPTH: usize = 2048;

/// Parses a single term expression.  Trailing non-whitespace input is rejected.
pub fn parse_term(source: &str) -> Result<TermExpr, TermParseError> {
    let mut parser = Parser::new(source);
    parser.skip_whitespace();
    if parser.peek().is_none() {
        return Err(parser.error("expected a term"));
    }
    let expr = parser.parse_expr(0)?;
    parser.skip_whitespace();
    if let Some(ch) = parser.peek() {
        return Err(parser.error(format!("unexpected trailing input starting with `{ch}`")));
    }
    Ok(expr)
}

struct Parser {
    chars: Vec<char>,
    pos: usize,
}

impl Parser {
    fn new(source: &str) -> Self {
        Self {
            chars: source.chars().collect(),
            pos: 0,
        }
    }

    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }

    fn bump(&mut self) -> Option<char> {
        let ch = self.peek()?;
        self.pos += 1;
        Some(ch)
    }

    fn skip_whitespace(&mut self) {
        while matches!(self.peek(), Some(ch) if ch.is_whitespace()) {
            self.pos += 1;
        }
    }

    fn error(&self, message: impl Into<String>) -> TermParseError {
        TermParseError {
            column: self.pos + 1,
            message: message.into(),
        }
    }

    fn parse_expr(&mut self, depth: usize) -> Result<TermExpr, TermParseError> {
        if depth > MAX_DEPTH {
            return Err(self.error("term nesting is too deep"));
        }
        self.skip_whitespace();
        if matches!(self.peek(), Some('λ') | Some('\\')) {
            return self.parse_lambda(depth);
        }
        match self.peek() {
            Some('(') => {
                self.bump();
                let mut items = Vec::new();
                loop {
                    self.skip_whitespace();
                    match self.peek() {
                        Some(')') => {
                            self.bump();
                            break;
                        }
                        None => return Err(self.error("unclosed `(`")),
                        Some(_) => items.push(self.parse_expr(depth + 1)?),
                    }
                }
                if items.is_empty() {
                    return Err(self.error("empty application `()`"));
                }
                Ok(TermExpr::List(items))
            }
            Some('$') => {
                self.bump();
                let name = self.take_atom();
                if name.is_empty() {
                    return Err(self.error("empty term reference after `$`"));
                }
                Ok(TermExpr::Ref(name))
            }
            Some('@') => Err(self.error("`@name` refers to a theorem step, not a term")),
            Some(')') => Err(self.error("unexpected `)`")),
            None => Err(self.error("expected a term")),
            Some(_) => {
                let atom = self.take_atom();
                if atom.is_empty() {
                    return Err(self.error("expected an atom"));
                }
                Ok(TermExpr::Atom(atom))
            }
        }
    }

    fn parse_lambda(&mut self, depth: usize) -> Result<TermExpr, TermParseError> {
        self.bump(); // `λ` or `\`
        self.skip_whitespace();
        let start = self.pos;
        while let Some(ch) = self.peek() {
            if ch == '.' || ch.is_whitespace() || matches!(ch, '(' | ')' | '$' | '@' | ',') {
                break;
            }
            self.pos += 1;
        }
        if self.pos == start {
            return Err(self.error("expected a lambda variable after `λ`"));
        }
        let param: String = self.chars[start..self.pos].iter().collect();
        self.skip_whitespace();
        if self.bump() != Some('.') {
            return Err(self.error(format!("expected `.` after lambda variable `{param}`")));
        }
        let body = self.parse_expr(depth + 1)?;
        Ok(TermExpr::Lambda {
            param,
            body: Box::new(body),
        })
    }

    fn take_atom(&mut self) -> String {
        let start = self.pos;
        while let Some(ch) = self.peek() {
            if ch.is_whitespace() || matches!(ch, '(' | ')' | '$' | '@' | ',') {
                break;
            }
            self.pos += 1;
        }
        self.chars[start..self.pos].iter().collect()
    }
}

/// Resolution of free atom names for one script file.
///
/// A top-level script uses [`AtomScope::top`], which defers to the kernel's
/// global atom table exactly like the surface syntax always did.  An
/// **imported** file gets a private scope instead: every free atom that is not
/// a fixed vocabulary constant becomes an unregistered kernel atom displayed as
/// `name@import`, and an import-time substitution (`import lib = "x.zp"
/// (a := 0)`) binds a parameter to a caller term instead of creating an atom.
///
/// Scoping is what keeps `import` composable: loading a lemma whose parameter
/// `a` is used at `Nat` can no longer pin the importer's own `a`, in either
/// direction.  It is untrusted elaboration - the kernel only sees atoms.
#[derive(Debug, Default, Clone)]
pub struct AtomScope {
    /// Import name used to display private parameters; `None` for top level.
    prefix: Option<String>,
    /// Canonical identity of the imported module, if this is an import scope.
    /// Parameter atoms are keyed by this, so two replays of the same module
    /// agree on their atoms.
    module: Option<String>,
    /// Substitutions requested by the importing script, by parameter name.
    subst: HashMap<String, TermId>,
    /// Names already resolved in this scope (private atoms and substitutions).
    bound: HashMap<String, TermId>,
}

impl AtomScope {
    /// The scope of a top-level script: no renaming, no substitutions.
    pub fn top() -> Self {
        Self::default()
    }

    /// The private scope of `import NAME = ...`.
    pub fn scoped(prefix: impl Into<String>) -> Self {
        Self {
            prefix: Some(prefix.into()),
            ..Self::default()
        }
    }

    /// The private scope of an import, with the canonical module identity that
    /// parameter atoms are keyed by.
    pub fn scoped_module(prefix: impl Into<String>, module: impl Into<String>) -> Self {
        Self {
            prefix: Some(prefix.into()),
            module: Some(module.into()),
            ..Self::default()
        }
    }

    /// Binds a parameter name to a caller term (`(name := term)`).
    pub fn substitute(&mut self, name: &str, term: TermId) {
        self.subst.insert(name.to_owned(), term);
    }

    /// Every parameter this scope resolved, private atoms and substitutions
    /// alike.  Importers re-export these as `$NAME::param`.
    pub fn bindings(&self) -> &HashMap<String, TermId> {
        &self.bound
    }

    /// Substitutions that never matched a free atom of the file.
    pub fn unused_substitutions(&self) -> Vec<String> {
        let mut names: Vec<String> = self
            .subst
            .keys()
            .filter(|name| !self.bound.contains_key(*name))
            .cloned()
            .collect();
        names.sort();
        names
    }

    fn resolve(&mut self, kernel: &mut Kernel, name: &str) -> TermId {
        if let Some(term) = self.bound.get(name) {
            return *term;
        }
        if let Some(term) = self.subst.get(name) {
            let term = *term;
            self.bound.insert(name.to_owned(), term);
            return term;
        }
        let Some(prefix) = self.prefix.as_deref() else {
            return constant_or_parameter(kernel, name);
        };
        if let Some(term) = constant_term(kernel, name) {
            return term;
        }
        // Only parameters are scoped.  When the module identity is known the
        // atom is canonical for that module, so every replay shares it; the
        // display marker still keeps trace output readable.
        let term = match self.module.as_deref() {
            Some(module) => kernel.canonical_scoped_atom(module, name, prefix),
            None => kernel.scoped_atom(&format!("{name}@{prefix}")),
        };
        self.bound.insert(name.to_owned(), term);
        term
    }
}

/// Resolves a fixed vocabulary constant, using the kernel's theory-aware
/// `is_constant_name` predicate.  In particular membership `∈` is a constant
/// in ZF/ZFC but an ordinary parameter in PA.
fn constant_term(kernel: &mut Kernel, name: &str) -> Option<TermId> {
    if !kernel.is_constant_name(name) {
        return None;
    }
    if name == "∈" {
        return Some(kernel.consts().mem);
    }
    Some(kernel.atom(name))
}

fn constant_or_parameter(kernel: &mut Kernel, name: &str) -> TermId {
    match constant_term(kernel, name) {
        Some(term) => term,
        None => kernel.atom(name),
    }
}

/// Interns a term expression, resolving `$name` references.
///
/// The error is a plain message; the script layer adds line and step context.
pub fn intern(
    kernel: &mut Kernel,
    env: &HashMap<String, TermId>,
    expr: &TermExpr,
) -> Result<TermId, String> {
    intern_scoped(kernel, env, &mut AtomScope::top(), expr)
}

/// Interns a term expression inside an [`AtomScope`].
pub fn intern_scoped(
    kernel: &mut Kernel,
    env: &HashMap<String, TermId>,
    scope: &mut AtomScope,
    expr: &TermExpr,
) -> Result<TermId, String> {
    let mut ctx = InternCtx { scopes: Vec::new() };
    intern_at(kernel, env, scope, expr, 0, &mut ctx)
}

/// Mutable state for one term elaboration.
///
/// `scopes` implements lexical shadowing for lambda-bound names.  Each binding
/// gets a fresh **unregistered** atom from [`Kernel::fresh_atom`], so a free
/// atom with the same textual name is a different `TermId` and cannot be
/// captured.  `$name` references are already interned, so they are not
/// affected by the lambda scope.
struct InternCtx {
    scopes: Vec<HashMap<String, TermId>>,
}

fn intern_at(
    kernel: &mut Kernel,
    env: &HashMap<String, TermId>,
    scope: &mut AtomScope,
    expr: &TermExpr,
    depth: usize,
    ctx: &mut InternCtx,
) -> Result<TermId, String> {
    if depth > MAX_DEPTH {
        return Err("term nesting is too deep".to_owned());
    }
    match expr {
        TermExpr::Atom(name) => {
            for frame in ctx.scopes.iter().rev() {
                if let Some(term) = frame.get(name) {
                    return Ok(*term);
                }
            }
            if name == "¬" {
                let c = kernel.consts();
                return Ok(kernel.app(c.comb_c, &[c.imp, c.falsity]));
            }
            // Surface-only zero-cost sugar.  `≥` and `>` are the flipped
            // relations `C ≤` / `C <`; `↔` is the proposition equality that the
            // existing `ax_iff_*` rules already operate on.  None of these is a
            // separate kernel constant.
            if name == "≥" {
                let c = kernel.consts();
                return Ok(kernel.app(c.comb_c, &[c.le]));
            }
            if name == ">" {
                let c = kernel.consts();
                return Ok(kernel.app(c.comb_c, &[c.lt]));
            }
            if name == "↔" {
                return Ok(kernel.consts().eq);
            }
            // Not bound lexically and not surface sugar: this is a constant or
            // a parameter, resolved by the enclosing import scope.
            Ok(scope.resolve(kernel, name))
        }
        TermExpr::Ref(name) => env
            .get(name)
            .copied()
            .ok_or_else(|| format!("unknown term reference `${name}`")),
        TermExpr::List(items) => {
            let Some((head, args)) = items.split_last() else {
                return Err("empty application `()`".to_owned());
            };
            // Surface-only, zero-cost order sugar.  `(a b ≥)` is the
            // primitive term `(b a ≤)`; `(a b >)` is `(b a <)`.  Handling the
            // applied form here keeps the elaborated term identical to the
            // primitive spelling (no combinator redex to reduce).
            if let TermExpr::Atom(name) = head {
                if matches!(name.as_str(), "≥" | ">")
                    && args.len() == 2
                    && !ctx.scopes.iter().any(|frame| frame.contains_key(name))
                {
                    let first = intern_at(kernel, env, scope, &args[0], depth + 1, ctx)?;
                    let second = intern_at(kernel, env, scope, &args[1], depth + 1, ctx)?;
                    let c = kernel.consts();
                    let relation = if name == "≥" { c.le } else { c.lt };
                    return Ok(kernel.app(relation, &[second, first]));
                }
            }
            let mut arg_ids = Vec::with_capacity(args.len());
            for arg in args {
                arg_ids.push(intern_at(kernel, env, scope, arg, depth + 1, ctx)?);
            }
            let head = intern_at(kernel, env, scope, head, depth + 1, ctx)?;
            let c = kernel.consts();
            let negation = kernel.app(c.comb_c, &[c.imp, c.falsity]);
            // Saturated negation elaborates to its implication definition,
            // including named aliases, while respecting lexical bindings.
            if head == negation && !arg_ids.is_empty() {
                let negated = kernel.app(c.imp, &[arg_ids[0], c.falsity]);
                return Ok(kernel.app(negated, &arg_ids[1..]));
            }
            Ok(kernel.app(head, &arg_ids))
        }
        TermExpr::Lambda { param, body } => {
            let fresh = kernel.fresh_atom(param);
            let mut binding = HashMap::new();
            binding.insert(param.clone(), fresh);
            ctx.scopes.push(binding);
            let body_result = intern_at(kernel, env, scope, body, depth + 1, ctx);
            ctx.scopes.pop();
            let body_term = body_result?;
            crate::bracket::abstract_over(kernel, fresh, body_term)
                .map_err(|message| format!("in λ{param}. body: {message}"))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse_ok(source: &str) -> TermExpr {
        parse_term(source).unwrap_or_else(|err| panic!("{source}: {err}"))
    }

    #[test]
    fn parses_rpn_lists() {
        assert_eq!(
            parse_ok("((0 0 +) 0 =)"),
            TermExpr::List(vec![
                TermExpr::List(vec![
                    TermExpr::Atom("0".into()),
                    TermExpr::Atom("0".into()),
                    TermExpr::Atom("+".into()),
                ]),
                TermExpr::Atom("0".into()),
                TermExpr::Atom("=".into()),
            ])
        );
    }

    #[test]
    fn parses_unicode_atoms() {
        assert_eq!(
            parse_ok("(→ natp (= G I Φ) Φ)"),
            TermExpr::List(vec![
                TermExpr::Atom("→".into()),
                TermExpr::Atom("natp".into()),
                TermExpr::List(vec![
                    TermExpr::Atom("=".into()),
                    TermExpr::Atom("G".into()),
                    TermExpr::Atom("I".into()),
                    TermExpr::Atom("Φ".into()),
                ]),
                TermExpr::Atom("Φ".into()),
            ])
        );
    }

    #[test]
    fn parses_references() {
        assert_eq!(parse_ok("$P"), TermExpr::Ref("P".into()));
        assert_eq!(
            parse_ok("(0 $P)"),
            TermExpr::List(vec![TermExpr::Atom("0".into()), TermExpr::Ref("P".into())])
        );
    }

    #[test]
    fn rejects_trailing_input() {
        assert!(parse_term("(0 0 +) junk").is_err());
        assert!(parse_term("((0 0 +)").is_err());
        assert!(parse_term("()").is_err());
        assert!(parse_term("@x").is_err());
    }

    #[test]
    fn interns_to_curried_tree() {
        let mut k = Kernel::new();
        let env = HashMap::new();
        let expr = parse_ok("((0 0 +) 0 =)");
        let term = intern(&mut k, &env, &expr).unwrap();
        assert_eq!(k.rpn(term), "((0 0 +) 0 =)");
    }

    #[test]
    fn the_head_last_calling_convention_flattens() {
        let mut k = Kernel::new();
        let env = HashMap::new();
        let a = intern(&mut k, &env, &parse_ok("(→ natp A Φ)")).unwrap();
        let b = intern(&mut k, &env, &parse_ok("(0 $P)")).unwrap_err();
        assert!(b.contains("$P"));
        let applied = k.app(a, &[k.consts().zero]);
        assert_eq!(k.rpn(applied), "(→ natp A 0 Φ)");

        let from_text = intern(&mut k, &env, &parse_ok("(0 (→ natp A Φ))")).unwrap();
        assert_eq!(from_text, applied);
    }

    #[test]
    fn parses_lambda_syntax() {
        match parse_ok("λn. ((0 n +) n =)") {
            TermExpr::Lambda { param, body } => {
                assert_eq!(param, "n");
                assert_eq!(*body, parse_ok("((0 n +) n =)"));
            }
            other => panic!("expected a lambda, got {other:?}"),
        }

        // ASCII `\` is accepted too, and the variable may be separated by
        // whitespace before the dot.
        match parse_ok(r"λ n . (n natp)") {
            TermExpr::Lambda { param, body } => {
                assert_eq!(param, "n");
                assert_eq!(*body, parse_ok("(n natp)"));
            }
            other => panic!("expected a lambda, got {other:?}"),
        }

        assert!(parse_term("λ. 0").is_err());
        assert!(parse_term("λn 0").is_err());
    }

    #[test]
    fn bracket_abstraction_compiles_the_zero_plus_identity() {
        let mut k = Kernel::new();
        let env = HashMap::new();
        let term = intern(&mut k, &env, &parse_ok("λn. ((0 n +) n =)")).unwrap();
        assert_eq!(k.rpn(term), "(= (0 +) I Φ)");
        // The internal fresh atom must not leak into the result.
        assert!(!k.rpn(term).contains('#'));
    }

    #[test]
    fn bracket_abstraction_eta_reduces() {
        let mut k = Kernel::new();
        let env = HashMap::new();
        let natp = intern(&mut k, &env, &parse_ok("λn. (n natp)")).unwrap();
        assert_eq!(k.rpn(natp), "natp");

        let i = intern(&mut k, &env, &parse_ok("λn. n")).unwrap();
        assert_eq!(k.rpn(i), "I");

        let k0 = intern(&mut k, &env, &parse_ok("λn. 0")).unwrap();
        assert_eq!(k.rpn(k0), "(0 K)");
    }

    #[test]
    fn bracket_abstraction_uses_a_lexical_scope() {
        let mut k = Kernel::new();
        let env = HashMap::new();
        // The inner lambda shadows the outer binding; the outer body sees the
        // inner result, and neither fresh atom survives.
        let term = intern(&mut k, &env, &parse_ok("λn. λn. (n natp)")).unwrap();
        assert_eq!(k.rpn(term), "(natp K)");
    }

    #[test]
    fn bracket_abstraction_does_not_capture_same_named_free_atoms() {
        let mut k = Kernel::new();
        let env = HashMap::new();
        // `x` is bound; `x#0` is a free atom whose textual name must not
        // collide with the internal binder placeholder.
        let term = intern(&mut k, &env, &parse_ok("λx. x#0")).unwrap();
        assert_eq!(k.rpn(term), "(x#0 K)");

        // Same check after the free atom already exists in the arena.
        let free = k.atom("x#0");
        assert_eq!(
            intern(&mut k, &env, &parse_ok("λx. x#0")).unwrap(),
            k.app(k.consts().comb_k, &[free])
        );
    }

    #[test]
    fn bracket_abstraction_keeps_b_for_non_functions() {
        let mut k = Kernel::new();
        let env = HashMap::new();
        // `(x 0)` is RPN for `0 x`: the head 0 is not a function.  Safe η must
        // not turn this into the constant 0.
        let term = intern(&mut k, &env, &parse_ok("λx. (x 0)")).unwrap();
        assert_eq!(k.rpn(term), "(0 I B)");
        let applied = k.app(term, &[k.consts().zero]);
        let err = k.ensure_prop(applied).expect_err("0 is not a function");
        assert_eq!(err.kind(), zeta_core::ErrorKind::IllSorted);
    }

    #[test]
    fn elaborates_order_and_iff_surface_sugar() {
        let mut k = Kernel::new();
        let env = HashMap::new();

        // `(a b ≥)` is the primitive `(b a ≤)`.
        let ge = intern(&mut k, &env, &parse_ok("((0 succ) 0 ≥)")).unwrap();
        assert_eq!(k.rpn(ge), "(0 (0 succ) ≤)");
        // `(a b >)` is the primitive `(b a <)`.
        let gt = intern(&mut k, &env, &parse_ok("((0 succ) 0 >)")).unwrap();
        assert_eq!(k.rpn(gt), "(0 (0 succ) <)");
        // `↔` is the proposition equality already used by `ax_iff_*`.
        let iff = intern(&mut k, &env, &parse_ok("((0 natp) (0 natp) ↔)")).unwrap();
        assert_eq!(k.rpn(iff), "((0 natp) (0 natp) =)");

        // Bare `≥` / `>` elaborate to the flipped-relation functions.
        let ge_fn = intern(&mut k, &env, &parse_ok("≥")).unwrap();
        assert_eq!(k.rpn(ge_fn), "(≤ C)");
        let gt_fn = intern(&mut k, &env, &parse_ok(">")).unwrap();
        assert_eq!(k.rpn(gt_fn), "(< C)");
        // Bare `↔` is the equality constant.
        let iff_fn = intern(&mut k, &env, &parse_ok("↔")).unwrap();
        assert_eq!(iff_fn, k.consts().eq);
    }

    #[test]
    fn bracket_abstraction_supports_nat_level_duplication() {
        let mut k = Kernel::new();
        let env = HashMap::new();
        let lambda = intern(&mut k, &env, &parse_ok("λn. ((n n +) n =)")).unwrap();
        let applied = k.app(lambda, &[k.consts().zero]);
        k.ensure_prop(applied).expect("S can return Nat");
    }
}
