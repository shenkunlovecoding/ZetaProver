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

/// Interns a term expression, resolving `$name` references.
///
/// The error is a plain message; the script layer adds line and step context.
pub fn intern(
    kernel: &mut Kernel,
    env: &HashMap<String, TermId>,
    expr: &TermExpr,
) -> Result<TermId, String> {
    intern_at(kernel, env, expr, 0)
}

fn intern_at(
    kernel: &mut Kernel,
    env: &HashMap<String, TermId>,
    expr: &TermExpr,
    depth: usize,
) -> Result<TermId, String> {
    if depth > MAX_DEPTH {
        return Err("term nesting is too deep".to_owned());
    }
    match expr {
        TermExpr::Atom(name) => Ok(kernel.atom(name)),
        TermExpr::Ref(name) => env
            .get(name)
            .copied()
            .ok_or_else(|| format!("unknown term reference `${name}`")),
        TermExpr::List(items) => {
            let Some((head, args)) = items.split_last() else {
                return Err("empty application `()`".to_owned());
            };
            let mut arg_ids = Vec::with_capacity(args.len());
            for arg in args {
                arg_ids.push(intern_at(kernel, env, arg, depth + 1)?);
            }
            let head = intern_at(kernel, env, head, depth + 1)?;
            Ok(kernel.app(head, &arg_ids))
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
}
