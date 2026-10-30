//! Flat proof scripts: parsing and execution.
//!
//! A proof script is a sequence of SSA-style steps, each naming one rule
//! application and referring to earlier steps.  There is no nesting, no control
//! flow and no tactic state:
//!
//! ```text
//! term P = (→ natp A Φ)
//!
//! plus0 = ax_plus_0()
//! inst0 = ax_forall_inst($P, 0)
//! step1 = mp(@plus0, @inst0)
//!
//! h = assume($natp_x)                       # {natp x} ⊢ natp x
//! ...
//! step = deduct(@open_proof, $natp_x)       # Γ ⊢ natp x → P
//! ```
//!
//! Execution is strictly sequential and stops at the first rejected step.  The
//! resulting [`Execution`] contains the closed conclusion; intermediate
//! [`Thm`] values never leave this module.

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::path::{Path, PathBuf};

use zeta_core::{Kernel, TermId, Thm};

use crate::display;
use crate::macros;
use crate::rules::{axiom_arity, is_known_rule, rule_arity};
use crate::term_text::{self, TermExpr};

/// A checked theorem-script import (`import NAME = "path.zp"`).
#[derive(Debug, Clone)]
pub struct ImportDef {
    /// Name bound to the imported closed theorem.
    pub name: String,
    /// Source path, resolved relative to the current process directory.
    pub path: String,
    /// One-based source line.
    pub line: usize,
}

/// A named term definition (`term NAME = ...`).
#[derive(Debug, Clone)]
pub struct TermDef {
    /// Definition name, referenced as `$name`.
    pub name: String,
    /// Parsed right-hand side.
    pub expr: TermExpr,
    /// One-based source line.
    pub line: usize,
}

/// One rule application.
#[derive(Debug, Clone)]
pub enum Call {
    /// `mp(@antecedent, @implication)`
    Mp { ante: String, imp: String },
    /// `congr(@a_eq_b, x)`
    Congr { eq: String, arg: TermExpr },
    /// `congr_fun(@a_eq_b, f)`
    CongrFun { eq: String, function: TermExpr },
    /// `rewrite(@equation, @target)`
    Rewrite { eq: String, target: String },
    /// `rewrite_at(@equation, @target, (0 1))`
    RewriteAt {
        eq: String,
        target: String,
        path: Vec<u32>,
    },
    /// `forall_intro(@p_x, p, x)`
    ForallIntro {
        thm: String,
        pred: TermExpr,
        param: TermExpr,
    },
    /// `ex_elim(p, x, q, @exists_p, @p_x_imp_q)`
    ExElim {
        pred: TermExpr,
        param: TermExpr,
        conclusion: TermExpr,
        exists: String,
        body: String,
    },
    /// `assume(P)`
    Assume { prop: TermExpr },
    /// `deduct(@d, H)`
    Deduct { thm: String, hypothesis: TermExpr },
    /// `instantiate_mp(@forall_p, p, x)`
    InstantiateMp {
        univ: String,
        pred: TermExpr,
        x: TermExpr,
    },
    /// `unfold_phi(@thm, f, g, h, x)`
    UnfoldPhi {
        target: String,
        f: TermExpr,
        g: TermExpr,
        h: TermExpr,
        x: TermExpr,
    },
    /// `unfold_i(@thm, x)`
    UnfoldI { target: String, x: TermExpr },
    /// `exfalso(@false, P)`
    Exfalso {
        falsity: String,
        proposition: TermExpr,
    },
    /// `deduct2(@thm, H1, H2)`
    Deduct2 {
        thm: String,
        first: TermExpr,
        second: TermExpr,
    },
    /// `deduct_mp(@premise, @implication, H)`
    DeductMp {
        premise: String,
        implication: String,
        hypothesis: TermExpr,
    },
    /// `rewrite_then_mp(@equation, @premise, @implication)`
    RewriteThenMp {
        eq: String,
        premise: String,
        implication: String,
    },
    /// `nat_ind(p, @base, @step)`
    NatInd {
        pred: TermExpr,
        base: String,
        step: String,
    },
    /// `iff_intro(@p_imp_q, @q_imp_p)`
    IffIntro { forward: String, backward: String },
    /// `weaken(@thm, P)`
    Weaken { thm: String, proposition: TermExpr },
    /// `unfold_pred(@thm, p, x)`
    UnfoldPred {
        target: String,
        pred: TermExpr,
        arg: TermExpr,
    },
    /// `fold_pred(@thm, p, x)`
    FoldPred {
        target: String,
        pred: TermExpr,
        arg: TermExpr,
    },
    /// `generalize(x, @thm)`
    Generalize { param: TermExpr, thm: String },
    /// `inst(@forall_p, x)`
    Inst { univ: String, x: TermExpr },
    /// `normalize(@thm)`
    Normalize { target: String },
    /// An axiom-schema instantiation.
    Axiom { rule: String, terms: Vec<TermExpr> },
}

impl Call {
    /// The rule name as written in the script.
    pub fn rule_name(&self) -> &str {
        match self {
            Call::Mp { .. } => "mp",
            Call::Congr { .. } => "congr",
            Call::CongrFun { .. } => "congr_fun",
            Call::Rewrite { .. } => "rewrite",
            Call::RewriteAt { .. } => "rewrite_at",
            Call::ForallIntro { .. } => "forall_intro",
            Call::ExElim { .. } => "ex_elim",
            Call::Assume { .. } => "assume",
            Call::Deduct { .. } => "deduct",
            Call::InstantiateMp { .. } => "instantiate_mp",
            Call::UnfoldPhi { .. } => "unfold_phi",
            Call::UnfoldI { .. } => "unfold_i",
            Call::Exfalso { .. } => "exfalso",
            Call::Deduct2 { .. } => "deduct2",
            Call::DeductMp { .. } => "deduct_mp",
            Call::RewriteThenMp { .. } => "rewrite_then_mp",
            Call::NatInd { .. } => "nat_ind",
            Call::IffIntro { .. } => "iff_intro",
            Call::Weaken { .. } => "weaken",
            Call::UnfoldPred { .. } => "unfold_pred",
            Call::FoldPred { .. } => "fold_pred",
            Call::Generalize { .. } => "generalize",
            Call::Inst { .. } => "inst",
            Call::Normalize { .. } => "normalize",
            Call::Axiom { rule, .. } => rule,
        }
    }
}

/// One named proof step.
#[derive(Debug, Clone)]
pub struct Step {
    /// Step name, referenced as `@name`.
    pub name: String,
    /// Rule application.
    pub call: Call,
    /// One-based source line.
    pub line: usize,
}

/// An optional `check <term>` directive.
#[derive(Debug, Clone)]
pub struct Check {
    /// Expected conclusion.
    pub expr: TermExpr,
    /// One-based source line.
    pub line: usize,
}

/// A parsed proof script.
#[derive(Debug, Clone, Default)]
pub struct Script {
    /// Imported closed theorem scripts, in source order.
    pub imports: Vec<ImportDef>,
    /// Term definitions, in source order.
    pub terms: Vec<TermDef>,
    /// Proof steps, in source order.
    pub steps: Vec<Step>,
    /// Optional final-goal assertion.
    pub check: Option<Check>,
}

/// A syntax error in a proof script.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {
    /// One-based source line.
    pub line: usize,
    /// Explanation.
    pub message: String,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "line {}: {}", self.line, self.message)
    }
}

impl std::error::Error for ParseError {}

/// Parses a complete proof script.
pub fn parse_script(source: &str) -> Result<Script, ParseError> {
    let mut script = Script::default();
    let mut term_names = HashSet::new();
    let mut step_names = HashSet::new();

    for (index, raw_line) in source.lines().enumerate() {
        let line_no = index + 1;
        let line = strip_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }

        let (first, rest) = split_first_word(line);
        match first {
            "import" => {
                let import = parse_import_def(rest, line_no)?;
                if !step_names.insert(import.name.clone()) {
                    return Err(ParseError {
                        line: line_no,
                        message: format!("duplicate imported theorem name `{}`", import.name),
                    });
                }
                script.imports.push(import);
            }
            "term" => {
                let def = parse_term_def(rest, line_no)?;
                if !term_names.insert(def.name.clone()) {
                    return Err(ParseError {
                        line: line_no,
                        message: format!("duplicate term definition `${}`", def.name),
                    });
                }
                script.terms.push(def);
            }
            "check" => {
                if script.check.is_some() {
                    return Err(ParseError {
                        line: line_no,
                        message: "duplicate `check` directive".to_owned(),
                    });
                }
                if rest.is_empty() {
                    return Err(ParseError {
                        line: line_no,
                        message: "`check` requires a term".to_owned(),
                    });
                }
                let expr = parse_term_at(rest, line_no, "in `check` directive")?;
                script.check = Some(Check {
                    expr,
                    line: line_no,
                });
            }
            _ => {
                let step = parse_step(line, line_no)?;
                if !step_names.insert(step.name.clone()) {
                    return Err(ParseError {
                        line: line_no,
                        message: format!("duplicate step name `{}`", step.name),
                    });
                }
                script.steps.push(step);
            }
        }
    }

    Ok(script)
}

fn strip_comment(line: &str) -> &str {
    match line.find('#') {
        Some(index) => &line[..index],
        None => line,
    }
}

fn split_first_word(line: &str) -> (&str, &str) {
    let line = line.trim_start();
    match line.find(char::is_whitespace) {
        Some(index) => (&line[..index], line[index..].trim_start()),
        None => (line, ""),
    }
}

fn parse_import_def(rest: &str, line: usize) -> Result<ImportDef, ParseError> {
    let Some(eq_index) = find_top_level_eq(rest) else {
        return Err(ParseError {
            line,
            message: "expected `import NAME = \"path.zp\"`".to_owned(),
        });
    };
    let name = rest[..eq_index].trim();
    if !is_identifier(name) {
        return Err(ParseError {
            line,
            message: format!("invalid import name `{name}`"),
        });
    }
    let path = rest[eq_index + 1..].trim();
    if path.len() < 2 || !path.starts_with('"') || !path.ends_with('"') {
        return Err(ParseError {
            line,
            message: "import path must be a quoted string".to_owned(),
        });
    }
    let path = &path[1..path.len() - 1];
    if path.is_empty() || path.contains('\0') {
        return Err(ParseError {
            line,
            message: "import path cannot be empty".to_owned(),
        });
    }
    Ok(ImportDef {
        name: name.to_owned(),
        path: path.to_owned(),
        line,
    })
}

fn parse_term_def(rest: &str, line: usize) -> Result<TermDef, ParseError> {
    let Some(eq_index) = find_top_level_eq(rest) else {
        return Err(ParseError {
            line,
            message: "expected `term NAME = <expr>`".to_owned(),
        });
    };
    let name = rest[..eq_index].trim();
    if !is_identifier(name) {
        return Err(ParseError {
            line,
            message: format!("invalid term name `{name}`"),
        });
    }
    let expr_src = rest[eq_index + 1..].trim();
    if expr_src.is_empty() {
        return Err(ParseError {
            line,
            message: format!("missing right-hand side for term `${name}`"),
        });
    }
    let expr = parse_term_at(expr_src, line, &format!("in term `${name}`"))?;
    Ok(TermDef {
        name: name.to_owned(),
        expr,
        line,
    })
}

fn parse_term_at(source: &str, line: usize, context: &str) -> Result<TermExpr, ParseError> {
    term_text::parse_term(source).map_err(|err| ParseError {
        line,
        message: format!("{context}: {err}"),
    })
}

fn parse_step(line: &str, line_no: usize) -> Result<Step, ParseError> {
    let Some(eq_index) = find_top_level_eq(line) else {
        return Err(ParseError {
            line: line_no,
            message: "expected `NAME = RULE(...)`".to_owned(),
        });
    };
    let name = line[..eq_index].trim();
    if !is_identifier(name) {
        return Err(ParseError {
            line: line_no,
            message: format!("invalid step name `{name}`"),
        });
    }
    let call_src = line[eq_index + 1..].trim();
    if call_src.is_empty() {
        return Err(ParseError {
            line: line_no,
            message: format!("missing rule call for step `{name}`"),
        });
    }
    let call = parse_call(call_src, line_no)?;
    Ok(Step {
        name: name.to_owned(),
        call,
        line: line_no,
    })
}

fn parse_call(source: &str, line: usize) -> Result<Call, ParseError> {
    let source = source.trim();
    if source.is_empty() {
        return Err(ParseError {
            line,
            message: "empty rule call".to_owned(),
        });
    }

    let split = source
        .char_indices()
        .find(|(_, ch)| *ch == '(' || ch.is_whitespace())
        .map(|(index, _)| index);
    let (rule, rest) = match split {
        Some(index) => (&source[..index], source[index..].trim_start()),
        None => (source, ""),
    };
    let rule = rule.trim();
    if rule.is_empty() {
        return Err(ParseError {
            line,
            message: format!("missing rule name in `{source}`"),
        });
    }
    if !is_known_rule(rule) {
        return Err(ParseError {
            line,
            message: format!("unknown rule `{rule}`"),
        });
    }

    let args = if rest.is_empty() {
        Vec::new()
    } else if rest.starts_with('(') {
        let close = matching_paren(rest).ok_or_else(|| ParseError {
            line,
            message: format!("unclosed `(` in rule call `{source}`"),
        })?;
        let trailing = rest[close + 1..].trim();
        if !trailing.is_empty() {
            return Err(ParseError {
                line,
                message: format!("unexpected trailing input `{trailing}` after rule call"),
            });
        }
        split_args(&rest[1..close], line)?
    } else {
        return Err(ParseError {
            line,
            message: format!("expected `(` after rule name `{rule}`"),
        });
    };

    build_call(rule, &args, line)
}

fn matching_paren(source: &str) -> Option<usize> {
    let mut depth = 0i32;
    for (index, ch) in source.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(index);
                }
                if depth < 0 {
                    return None;
                }
            }
            _ => {}
        }
    }
    None
}

fn split_args(inner: &str, line: usize) -> Result<Vec<&str>, ParseError> {
    let inner = inner.trim();
    if inner.is_empty() {
        return Ok(Vec::new());
    }

    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    for (index, ch) in inner.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth < 0 {
                    return Err(ParseError {
                        line,
                        message: "unbalanced `)` in argument list".to_owned(),
                    });
                }
            }
            ',' if depth == 0 => {
                let part = inner[start..index].trim();
                if part.is_empty() {
                    return Err(ParseError {
                        line,
                        message: "empty argument in rule call".to_owned(),
                    });
                }
                parts.push(part);
                start = index + 1;
            }
            _ => {}
        }
    }
    if depth != 0 {
        return Err(ParseError {
            line,
            message: "unbalanced parentheses in argument list".to_owned(),
        });
    }
    let last = inner[start..].trim();
    if last.is_empty() {
        return Err(ParseError {
            line,
            message: "empty argument after `,`".to_owned(),
        });
    }
    parts.push(last);
    Ok(parts)
}

fn build_call(rule: &str, args: &[&str], line: usize) -> Result<Call, ParseError> {
    // The public rule table is the single source of truth for arity; every
    // branch below checks against it.
    let arity = rule_arity(rule).expect("known rule has an arity");
    match rule {
        "mp" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::Mp {
                ante: step_reference(args[0], line)?,
                imp: step_reference(args[1], line)?,
            })
        }
        "congr" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::Congr {
                eq: step_reference(args[0], line)?,
                arg: parse_term_at(args[1], line, "argument of `congr`")?,
            })
        }
        "congr_fun" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::CongrFun {
                eq: step_reference(args[0], line)?,
                function: parse_term_at(args[1], line, "function of `congr_fun`")?,
            })
        }
        "rewrite" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::Rewrite {
                eq: step_reference(args[0], line)?,
                target: step_reference(args[1], line)?,
            })
        }
        "rewrite_at" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::RewriteAt {
                eq: step_reference(args[0], line)?,
                target: step_reference(args[1], line)?,
                path: parse_path(args[2], line)?,
            })
        }
        "forall_intro" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::ForallIntro {
                pred: parse_term_at(args[0], line, "predicate of `forall_intro`")?,
                param: parse_term_at(args[1], line, "parameter of `forall_intro`")?,
                thm: step_reference(args[2], line)?,
            })
        }
        "ex_elim" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::ExElim {
                pred: parse_term_at(args[0], line, "predicate of `ex_elim`")?,
                param: parse_term_at(args[1], line, "eigenparameter of `ex_elim`")?,
                conclusion: parse_term_at(args[2], line, "conclusion of `ex_elim`")?,
                exists: step_reference(args[3], line)?,
                body: step_reference(args[4], line)?,
            })
        }
        "assume" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::Assume {
                prop: parse_term_at(args[0], line, "hypothesis of `assume`")?,
            })
        }
        "deduct" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::Deduct {
                thm: step_reference(args[0], line)?,
                hypothesis: parse_term_at(args[1], line, "hypothesis of `deduct`")?,
            })
        }
        "instantiate_mp" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::InstantiateMp {
                univ: step_reference(args[0], line)?,
                pred: parse_term_at(args[1], line, "predicate of `instantiate_mp`")?,
                x: parse_term_at(args[2], line, "argument of `instantiate_mp`")?,
            })
        }
        "unfold_phi" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::UnfoldPhi {
                target: step_reference(args[0], line)?,
                f: parse_term_at(args[1], line, "f in `unfold_phi`")?,
                g: parse_term_at(args[2], line, "g in `unfold_phi`")?,
                h: parse_term_at(args[3], line, "h in `unfold_phi`")?,
                x: parse_term_at(args[4], line, "x in `unfold_phi`")?,
            })
        }
        "unfold_i" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::UnfoldI {
                target: step_reference(args[0], line)?,
                x: parse_term_at(args[1], line, "argument of `unfold_i`")?,
            })
        }
        "exfalso" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::Exfalso {
                falsity: step_reference(args[0], line)?,
                proposition: parse_term_at(args[1], line, "proposition of `exfalso`")?,
            })
        }
        "deduct2" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::Deduct2 {
                thm: step_reference(args[0], line)?,
                first: parse_term_at(args[1], line, "first hypothesis of `deduct2`")?,
                second: parse_term_at(args[2], line, "second hypothesis of `deduct2`")?,
            })
        }
        "deduct_mp" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::DeductMp {
                premise: step_reference(args[0], line)?,
                implication: step_reference(args[1], line)?,
                hypothesis: parse_term_at(args[2], line, "hypothesis of `deduct_mp`")?,
            })
        }
        "rewrite_then_mp" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::RewriteThenMp {
                eq: step_reference(args[0], line)?,
                premise: step_reference(args[1], line)?,
                implication: step_reference(args[2], line)?,
            })
        }
        "nat_ind" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::NatInd {
                pred: parse_term_at(args[0], line, "predicate of `nat_ind`")?,
                base: step_reference(args[1], line)?,
                step: step_reference(args[2], line)?,
            })
        }
        "iff_intro" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::IffIntro {
                forward: step_reference(args[0], line)?,
                backward: step_reference(args[1], line)?,
            })
        }
        "weaken" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::Weaken {
                thm: step_reference(args[0], line)?,
                proposition: parse_term_at(args[1], line, "proposition of `weaken`")?,
            })
        }
        "unfold_pred" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::UnfoldPred {
                target: step_reference(args[0], line)?,
                pred: parse_term_at(args[1], line, "predicate of `unfold_pred`")?,
                arg: parse_term_at(args[2], line, "argument of `unfold_pred`")?,
            })
        }
        "fold_pred" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::FoldPred {
                target: step_reference(args[0], line)?,
                pred: parse_term_at(args[1], line, "predicate of `fold_pred`")?,
                arg: parse_term_at(args[2], line, "argument of `fold_pred`")?,
            })
        }
        "generalize" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::Generalize {
                param: parse_term_at(args[0], line, "parameter of `generalize`")?,
                thm: step_reference(args[1], line)?,
            })
        }
        "inst" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::Inst {
                univ: step_reference(args[0], line)?,
                x: parse_term_at(args[1], line, "argument of `inst`")?,
            })
        }
        "normalize" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::Normalize {
                target: step_reference(args[0], line)?,
            })
        }
        _ => {
            let expected = axiom_arity(rule).expect("known rule has an arity");
            require_arity(rule, args, expected, line)?;
            let mut terms = Vec::with_capacity(args.len());
            for arg in args {
                terms.push(parse_term_at(arg, line, &format!("argument of `{rule}`"))?);
            }
            Ok(Call::Axiom {
                rule: rule.to_owned(),
                terms,
            })
        }
    }
}

fn require_arity(
    rule: &str,
    args: &[&str],
    expected: usize,
    line: usize,
) -> Result<(), ParseError> {
    if args.len() == expected {
        Ok(())
    } else {
        Err(ParseError {
            line,
            message: format!(
                "rule `{rule}` expects {expected} argument(s), got {}",
                args.len()
            ),
        })
    }
}

/// Splits a `@name` step reference.
fn step_reference(source: &str, line: usize) -> Result<String, ParseError> {
    let source = source.trim();
    let Some(name) = source.strip_prefix('@') else {
        return Err(ParseError {
            line,
            message: format!("expected a step reference `@name`, got `{source}`"),
        });
    };
    if !is_identifier(name) {
        return Err(ParseError {
            line,
            message: format!("invalid step reference `@{name}`"),
        });
    }
    Ok(name.to_owned())
}

fn parse_path(source: &str, line: usize) -> Result<Vec<u32>, ParseError> {
    let source = source.trim();
    let Some(inner) = source.strip_prefix('(').and_then(|s| s.strip_suffix(')')) else {
        return Err(ParseError {
            line,
            message: format!("expected a path `(0 1 ...)`, got `{source}`"),
        });
    };
    let inner = inner.trim();
    if inner.is_empty() {
        return Ok(Vec::new());
    }
    let mut path = Vec::new();
    for token in inner.split_whitespace() {
        let index: u32 = token.parse().map_err(|_| ParseError {
            line,
            message: format!("path index `{token}` is not a non-negative integer"),
        })?;
        path.push(index);
    }
    Ok(path)
}

fn find_top_level_eq(source: &str) -> Option<usize> {
    let mut depth = 0i32;
    for (index, ch) in source.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth -= 1,
            '=' if depth == 0 => return Some(index),
            _ => {}
        }
    }
    None
}

fn is_identifier(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == '_') {
        return false;
    }
    chars.all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
}

// ---------------------------------------------------------------------------
// execution
// ---------------------------------------------------------------------------

/// A checked step, with its resulting proposition.
#[derive(Debug, Clone)]
pub struct ExecutedStep {
    /// Step name.
    pub name: String,
    /// Rule name.
    pub rule: String,
    /// Resulting proposition.
    pub prop: TermId,
    /// Undischarged hypotheses of the derivation at this step.  Empty for a
    /// closed theorem.
    pub hypotheses: Vec<TermId>,
    /// One-based source line.
    pub line: usize,
}

/// The result of executing a script.
///
/// A successful execution always has a closed conclusion (`Γ = ∅`); open
/// intermediate steps from `assume` are allowed only when they are discharged
/// by `deduct` before the script ends.
#[derive(Debug, Clone)]
pub struct Execution {
    /// All checked steps, in order.
    pub steps: Vec<ExecutedStep>,
    /// The last step's theorem; always closed.
    pub conclusion: Thm,
}

/// A failure while executing a script.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExecError {
    /// One-based source line.
    pub line: usize,
    /// Step name, if the failure belongs to a step.
    pub step: Option<String>,
    /// Explanation.
    pub message: String,
    /// Number of steps that were checked successfully before the failure.
    pub completed: usize,
}

impl fmt::Display for ExecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.step {
            Some(step) => write!(f, "line {}: step `{}`: {}", self.line, step, self.message),
            None => write!(f, "line {}: {}", self.line, self.message),
        }
    }
}

impl std::error::Error for ExecError {}

/// Executes a script against a kernel, stopping at the first rejected step.
pub fn execute(script: &Script, kernel: &mut Kernel) -> Result<Execution, ExecError> {
    let base = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    execute_with_base(script, kernel, &base)
}

/// Executes a script while resolving imports relative to `base_dir`.
pub fn execute_with_base(
    script: &Script,
    kernel: &mut Kernel,
    base_dir: &Path,
) -> Result<Execution, ExecError> {
    execute_at_depth(script, kernel, base_dir, 0)
}

const MAX_IMPORT_DEPTH: usize = 32;

fn execute_at_depth(
    script: &Script,
    kernel: &mut Kernel,
    base_dir: &Path,
    depth: usize,
) -> Result<Execution, ExecError> {
    if depth > MAX_IMPORT_DEPTH {
        return Err(ExecError {
            line: 1,
            step: None,
            message: format!("import nesting exceeds {MAX_IMPORT_DEPTH} levels"),
            completed: 0,
        });
    }
    let mut term_env: HashMap<String, TermId> = HashMap::new();
    for def in &script.terms {
        let term =
            term_text::intern(kernel, &term_env, &def.expr).map_err(|message| ExecError {
                line: def.line,
                step: Some(format!("term ${}", def.name)),
                message,
                completed: 0,
            })?;
        term_env.insert(def.name.clone(), term);
    }

    let mut thm_env: HashMap<String, Thm> = HashMap::new();
    let mut executed = Vec::with_capacity(script.imports.len() + script.steps.len());
    for import in &script.imports {
        let import_path = base_dir.join(&import.path);
        let source = std::fs::read_to_string(&import_path).map_err(|err| ExecError {
            line: import.line,
            step: Some(format!("import {}", import.name)),
            message: format!("cannot read imported proof `{}`: {err}", import.path),
            completed: executed.len(),
        })?;
        let imported = parse_script(&source).map_err(|err| ExecError {
            line: import.line,
            step: Some(format!("import {}", import.name)),
            message: format!("cannot parse imported proof `{}`: {err}", import.path),
            completed: executed.len(),
        })?;
        let imported_base = import_path.parent().unwrap_or(base_dir);
        let imported_execution = execute_at_depth(&imported, kernel, imported_base, depth + 1)
            .map_err(|err| ExecError {
                line: import.line,
                step: Some(format!("import {}", import.name)),
                message: format!("imported proof `{}` failed: {err}", import.path),
                completed: executed.len(),
            })?;
        for step in &imported_execution.steps {
            executed.push(ExecutedStep {
                name: format!("{}::{}", import.name, step.name),
                rule: format!("import/{}", step.rule),
                prop: step.prop,
                hypotheses: step.hypotheses.clone(),
                line: import.line,
            });
        }
        let imported_conclusion = imported_execution.conclusion;
        thm_env.insert(import.name.clone(), imported_conclusion);
    }
    let mut last_thm: Option<Thm> = script
        .imports
        .last()
        .and_then(|import| thm_env.get(&import.name).copied());

    for step in &script.steps {
        let parts =
            run_step(kernel, &term_env, &thm_env, &step.call).map_err(|message| ExecError {
                line: step.line,
                step: Some(step.name.clone()),
                message,
                completed: executed.len(),
            })?;
        let total = parts.len();
        for (index, (rule, thm)) in parts.into_iter().enumerate() {
            let name = if total == 1 {
                step.name.clone()
            } else {
                format!("{}#{}", step.name, index + 1)
            };
            let hypotheses = kernel
                .hypotheses(&thm)
                .map_err(|err| ExecError {
                    line: step.line,
                    step: Some(step.name.clone()),
                    message: format!("cannot read hypotheses: {err}"),
                    completed: executed.len(),
                })?
                .to_vec();
            executed.push(ExecutedStep {
                name,
                rule,
                prop: thm.prop(),
                hypotheses,
                line: step.line,
            });
            if index + 1 == total {
                thm_env.insert(step.name.clone(), thm);
            }
            last_thm = Some(thm);
        }
    }

    let Some(conclusion) = last_thm else {
        return Err(ExecError {
            line: 1,
            step: None,
            message: "proof has no steps".to_owned(),
            completed: 0,
        });
    };

    // A proof script may use `assume`/`deduct` internally, but the final
    // derivation must be closed.  Ask the kernel gate directly so the
    // executor and the trusted core agree on the condition.
    if let Err(err) = kernel.close(&conclusion) {
        let line = executed.last().map(|step| step.line).unwrap_or(1);
        return Err(ExecError {
            line,
            step: None,
            message: format!(
                "proof is not closed: {err}\n  use `deduct` to discharge the remaining hypotheses"
            ),
            completed: executed.len(),
        });
    }

    if let Some(check) = &script.check {
        let expected =
            term_text::intern(kernel, &term_env, &check.expr).map_err(|message| ExecError {
                line: check.line,
                step: None,
                message,
                completed: executed.len(),
            })?;
        kernel.ensure_prop(expected).map_err(|err| ExecError {
            line: check.line,
            step: None,
            message: format!("check target: {err}"),
            completed: executed.len(),
        })?;
        if expected != conclusion.prop()
            && !equivalent_universals(kernel, expected, conclusion.prop())
        {
            return Err(ExecError {
                line: check.line,
                step: None,
                message: format!(
                    "check failed\n  expected: {}\n  proved:   {}",
                    display::pretty(kernel, expected),
                    display::pretty(kernel, conclusion.prop())
                ),
                completed: executed.len(),
            });
        }
    }

    Ok(Execution {
        steps: executed,
        conclusion,
    })
}

/// Whether two universal propositions `∀ p` and `∀ q` agree on a fresh
/// parameter.
///
/// The kernel compares propositions syntactically, so a `check` target written
/// with a readable `λ` predicate would not match the folded point-free
/// predicate that `generalize` produces.  Both sides are normalized at a fresh
/// parameter before comparing; this is an untrusted convenience for the check
/// directive, not a new proof rule.
fn equivalent_universals(kernel: &mut Kernel, expected: TermId, proved: TermId) -> bool {
    let Some(expected_pred) = universal_predicate(kernel, expected) else {
        return false;
    };
    let Some(proved_pred) = universal_predicate(kernel, proved) else {
        return false;
    };
    let probe = kernel.atom("__check_probe");
    let Ok(expected_normal) = macros::normal_form(kernel, expected_pred, probe) else {
        return false;
    };
    let Ok(proved_normal) = macros::normal_form(kernel, proved_pred, probe) else {
        return false;
    };
    expected_normal == proved_normal
}

fn universal_predicate(kernel: &Kernel, prop: TermId) -> Option<TermId> {
    let (head, args) = kernel.as_app(prop)?;
    if kernel.atom_name(head) == "∀" && args.len() == 1 {
        Some(args[0])
    } else {
        None
    }
}

fn run_step(
    kernel: &mut Kernel,
    term_env: &HashMap<String, TermId>,
    thm_env: &HashMap<String, Thm>,
    call: &Call,
) -> Result<Vec<(String, Thm)>, String> {
    match call {
        Call::Mp { ante, imp } => {
            let antecedent = lookup_thm(thm_env, ante)?;
            let implication = lookup_thm(thm_env, imp)?;
            let thm = kernel
                .mp(antecedent, implication)
                .map_err(|err| format!("mp: {err}"))?;
            Ok(vec![("mp".to_owned(), thm)])
        }
        Call::Congr { eq, arg } => {
            let equation = lookup_thm(thm_env, eq)?;
            let arg = intern_term(kernel, term_env, arg)?;
            let thm = kernel
                .congr(equation, arg)
                .map_err(|err| format!("congr: {err}"))?;
            Ok(vec![("congr".to_owned(), thm)])
        }
        Call::CongrFun { eq, function } => {
            let equation = lookup_thm(thm_env, eq)?;
            let function = intern_term(kernel, term_env, function)?;
            let thm = kernel
                .congr_fun(equation, function)
                .map_err(|err| format!("congr_fun: {err}"))?;
            Ok(vec![("congr_fun".to_owned(), thm)])
        }
        Call::Rewrite { eq, target } => {
            let equation = lookup_thm(thm_env, eq)?;
            let target = lookup_thm(thm_env, target)?;
            let thm = kernel
                .rewrite(equation, target)
                .map_err(|err| format!("rewrite: {err}"))?;
            Ok(vec![("rewrite".to_owned(), thm)])
        }
        Call::RewriteAt { eq, target, path } => {
            let equation = lookup_thm(thm_env, eq)?;
            let target = lookup_thm(thm_env, target)?;
            let thm = kernel
                .rewrite_at(equation, target, path)
                .map_err(|err| format!("rewrite_at: {err}"))?;
            Ok(vec![("rewrite_at".to_owned(), thm)])
        }
        Call::ForallIntro { thm, pred, param } => {
            let proof = lookup_thm(thm_env, thm)?;
            let pred = intern_term(kernel, term_env, pred)?;
            let param = intern_term(kernel, term_env, param)?;
            let result = kernel
                .forall_intro(pred, param, proof)
                .map_err(|err| format!("forall_intro: {err}"))?;
            Ok(vec![("forall_intro".to_owned(), result)])
        }
        Call::ExElim {
            pred,
            param,
            conclusion,
            exists,
            body,
        } => {
            let pred = intern_term(kernel, term_env, pred)?;
            let param = intern_term(kernel, term_env, param)?;
            let conclusion = intern_term(kernel, term_env, conclusion)?;
            let exists = lookup_thm(thm_env, exists)?;
            let body = lookup_thm(thm_env, body)?;
            let result = kernel
                .ex_elim(pred, param, conclusion, exists, body)
                .map_err(|err| format!("ex_elim: {err}"))?;
            Ok(vec![("ex_elim".to_owned(), result)])
        }
        Call::Assume { prop } => {
            let prop = intern_term(kernel, term_env, prop)?;
            let thm = kernel
                .assume(prop)
                .map_err(|err| format!("assume: {err}"))?;
            Ok(vec![("assume".to_owned(), thm)])
        }
        Call::Deduct { thm, hypothesis } => {
            let proof = lookup_thm(thm_env, thm)?;
            let hypothesis = intern_term(kernel, term_env, hypothesis)?;
            let result = kernel
                .deduct(proof, hypothesis)
                .map_err(|err| format!("deduct: {err}"))?;
            Ok(vec![("deduct".to_owned(), result)])
        }
        Call::NatInd { pred, base, step } => {
            let pred = intern_term(kernel, term_env, pred)?;
            let base = lookup_thm(thm_env, base)?;
            let step = lookup_thm(thm_env, step)?;
            let expansion = macros::nat_ind(kernel, pred, base, step)
                .map_err(|err| format!("nat_ind: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::IffIntro { forward, backward } => {
            let forward = lookup_thm(thm_env, forward)?;
            let backward = lookup_thm(thm_env, backward)?;
            let expansion = macros::iff_intro(kernel, forward, backward)
                .map_err(|err| format!("iff_intro: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::Weaken { thm, proposition } => {
            let thm = lookup_thm(thm_env, thm)?;
            let proposition = intern_term(kernel, term_env, proposition)?;
            let expansion =
                macros::weaken(kernel, thm, proposition).map_err(|err| format!("weaken: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::UnfoldPred { target, pred, arg } => {
            let target = lookup_thm(thm_env, target)?;
            let pred = intern_term(kernel, term_env, pred)?;
            let arg = intern_term(kernel, term_env, arg)?;
            let expansion = macros::unfold_pred(kernel, target, pred, arg)
                .map_err(|err| format!("unfold_pred: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::FoldPred { target, pred, arg } => {
            let target = lookup_thm(thm_env, target)?;
            let pred = intern_term(kernel, term_env, pred)?;
            let arg = intern_term(kernel, term_env, arg)?;
            let expansion = macros::fold_pred(kernel, target, pred, arg)
                .map_err(|err| format!("fold_pred: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::Generalize { param, thm } => {
            let thm = lookup_thm(thm_env, thm)?;
            let param = intern_term(kernel, term_env, param)?;
            let expansion = macros::generalize(kernel, thm, param)
                .map_err(|err| format!("generalize: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::Inst { univ, x } => {
            let univ = lookup_thm(thm_env, univ)?;
            let x = intern_term(kernel, term_env, x)?;
            let expansion = macros::inst(kernel, univ, x).map_err(|err| format!("inst: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::Normalize { target } => {
            let target = lookup_thm(thm_env, target)?;
            let expansion =
                macros::normalize(kernel, target).map_err(|err| format!("normalize: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::InstantiateMp { univ, pred, x } => {
            let univ = lookup_thm(thm_env, univ)?;
            let pred = intern_term(kernel, term_env, pred)?;
            let x = intern_term(kernel, term_env, x)?;
            let expansion = macros::instantiate_mp(kernel, univ, pred, x)
                .map_err(|err| format!("instantiate_mp: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::UnfoldPhi { target, f, g, h, x } => {
            let target = lookup_thm(thm_env, target)?;
            let f = intern_term(kernel, term_env, f)?;
            let g = intern_term(kernel, term_env, g)?;
            let h = intern_term(kernel, term_env, h)?;
            let x = intern_term(kernel, term_env, x)?;
            let expansion = macros::unfold_phi(kernel, target, f, g, h, x)
                .map_err(|err| format!("unfold_phi: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::UnfoldI { target, x } => {
            let target = lookup_thm(thm_env, target)?;
            let x = intern_term(kernel, term_env, x)?;
            let expansion =
                macros::unfold_i(kernel, target, x).map_err(|err| format!("unfold_i: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::Exfalso {
            falsity,
            proposition,
        } => {
            let falsity = lookup_thm(thm_env, falsity)?;
            let proposition = intern_term(kernel, term_env, proposition)?;
            let expansion = macros::exfalso(kernel, falsity, proposition)
                .map_err(|err| format!("exfalso: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::Deduct2 { thm, first, second } => {
            let theorem = lookup_thm(thm_env, thm)?;
            let first = intern_term(kernel, term_env, first)?;
            let second = intern_term(kernel, term_env, second)?;
            let expansion = macros::deduct2(kernel, theorem, first, second)
                .map_err(|err| format!("deduct2: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::DeductMp {
            premise,
            implication,
            hypothesis,
        } => {
            let premise = lookup_thm(thm_env, premise)?;
            let implication = lookup_thm(thm_env, implication)?;
            let hypothesis = intern_term(kernel, term_env, hypothesis)?;
            let expansion = macros::deduct_mp(kernel, premise, implication, hypothesis)
                .map_err(|err| format!("deduct_mp: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::RewriteThenMp {
            eq,
            premise,
            implication,
        } => {
            let equation = lookup_thm(thm_env, eq)?;
            let premise = lookup_thm(thm_env, premise)?;
            let implication = lookup_thm(thm_env, implication)?;
            let expansion = macros::rewrite_then_mp(kernel, equation, premise, implication)
                .map_err(|err| format!("rewrite_then_mp: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::Axiom { rule, terms } => {
            let mut ids = Vec::with_capacity(terms.len());
            for (index, expr) in terms.iter().enumerate() {
                let id = term_text::intern(kernel, term_env, expr)
                    .map_err(|message| format!("argument {}: {message}", index + 1))?;
                ids.push(id);
            }
            let thm = run_axiom(kernel, rule, &ids)?;
            Ok(vec![(rule.clone(), thm)])
        }
    }
}

fn intern_term(
    kernel: &mut Kernel,
    term_env: &HashMap<String, TermId>,
    expr: &TermExpr,
) -> Result<TermId, String> {
    term_text::intern(kernel, term_env, expr)
}

fn expansion_steps(expansion: macros::Expansion) -> Vec<(String, Thm)> {
    expansion
        .calls
        .into_iter()
        .map(|call| (call.rule.to_owned(), call.thm))
        .collect()
}

fn lookup_thm<'a>(env: &'a HashMap<String, Thm>, name: &str) -> Result<&'a Thm, String> {
    env.get(name)
        .ok_or_else(|| format!("unknown or not-yet-proved step `@{name}`"))
}

fn run_axiom(kernel: &mut Kernel, rule: &str, terms: &[TermId]) -> Result<Thm, String> {
    let arity = axiom_arity(rule).ok_or_else(|| format!("unknown rule `{rule}`"))?;
    if terms.len() != arity {
        return Err(format!(
            "rule `{rule}` expects {arity} term argument(s), got {}",
            terms.len()
        ));
    }

    let result = match rule {
        "ax_false_elim" => kernel.ax_false_elim(terms[0]),
        "ax_eq_refl" => kernel.ax_eq_refl(terms[0]),
        "ax_eq_sym" => kernel.ax_eq_sym(terms[0], terms[1]),
        "ax_eq_trans" => kernel.ax_eq_trans(terms[0], terms[1], terms[2]),
        "ax_iff_left" => kernel.ax_iff_left(terms[0], terms[1]),
        "ax_iff_right" => kernel.ax_iff_right(terms[0], terms[1]),
        "ax_I" => kernel.ax_i(terms[0]),
        "ax_K" => kernel.ax_k(terms[0], terms[1]),
        "ax_B" => kernel.ax_b(terms[0], terms[1], terms[2]),
        "ax_C" => kernel.ax_c(terms[0], terms[1], terms[2]),
        "ax_S" => kernel.ax_s(terms[0], terms[1], terms[2]),
        "ax_Phi" => kernel.ax_phi(terms[0], terms[1], terms[2], terms[3]),
        "ax_natp_0" => kernel.ax_natp_0(),
        "ax_natp_plus" => kernel.ax_natp_plus(terms[0], terms[1]),
        "ax_natp_succ" => kernel.ax_natp_succ(),
        "ax_plus_0" => kernel.ax_plus_0(),
        "ax_plus_succ" => kernel.ax_plus_succ(terms[0], terms[1]),
        "ax_succ_ne_zero" => kernel.ax_succ_ne_zero(),
        "ax_succ_injective" => kernel.ax_succ_injective(terms[0], terms[1]),
        "ax_le_refl" => kernel.ax_le_refl(terms[0]),
        "ax_le_zero" => kernel.ax_le_zero(terms[0]),
        "ax_le_succ" => kernel.ax_le_succ(terms[0]),
        "ax_le_trans" => kernel.ax_le_trans(terms[0], terms[1], terms[2]),
        "ax_le_antisym" => kernel.ax_le_antisym(terms[0], terms[1]),
        "ax_le_succ_congr" => kernel.ax_le_succ_congr(terms[0], terms[1]),
        "ax_le_succ_reflect" => kernel.ax_le_succ_reflect(terms[0], terms[1]),
        "ax_lt_le_succ" => kernel.ax_lt_le_succ(terms[0], terms[1]),
        "ax_le_succ_lt" => kernel.ax_le_succ_lt(terms[0], terms[1]),
        "ax_not_lt_zero" => kernel.ax_not_lt_zero(terms[0]),
        "ax_le_plus" => kernel.ax_le_plus(terms[0], terms[1], terms[2]),
        "ax_le_plus_cancel" => kernel.ax_le_plus_cancel(terms[0], terms[1], terms[2]),
        "ax_le_plus_left" => kernel.ax_le_plus_left(terms[0], terms[1], terms[2]),
        "ax_le_plus_cancel_left" => kernel.ax_le_plus_cancel_left(terms[0], terms[1], terms[2]),
        "ax_sub_0" => kernel.ax_sub_0(terms[0]),
        "ax_sub_zero" => kernel.ax_sub_zero(terms[0]),
        "ax_sub_succ" => kernel.ax_sub_succ(terms[0], terms[1]),
        "ax_natp_sub" => kernel.ax_natp_sub(terms[0], terms[1]),
        "ax_natp_succ_inv" => kernel.ax_natp_succ_inv(terms[0]),
        "ax_natp_plus_inv" => kernel.ax_natp_plus_inv(terms[0], terms[1]),
        "ax_or_intro_left" => kernel.ax_or_intro_left(terms[0], terms[1]),
        "ax_or_intro_right" => kernel.ax_or_intro_right(terms[0], terms[1]),
        "ax_or_elim" => kernel.ax_or_elim(terms[0], terms[1], terms[2]),
        "ax_nat_ind" => kernel.ax_nat_ind(terms[0]),
        "ax_forall_inst" => kernel.ax_forall_inst(terms[0], terms[1]),
        "ax_ex_intro" => kernel.ax_ex_intro(terms[0], terms[1]),
        "ax_iff_intro" => kernel.ax_iff_intro(terms[0], terms[1]),
        "ax_imp_1" => kernel.ax_imp_1(terms[0], terms[1]),
        _ => return Err(format!("unknown rule `{rule}`")),
    };
    result.map_err(|err| format!("{rule}: {err}"))
}
