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
use crate::rules::{axiom_arity, is_classical_axiom, is_known_rule, rule_arity};
use crate::term_text::{self, AtomScope, TermExpr};

/// A checked theorem-script import (`import NAME = "path.zp"`).
///
/// Importing replays the file in the caller's kernel, exposes every named step
/// as `@NAME::step`, and additionally binds `NAME` itself to the file's final
/// (closed) theorem.  Optional `(param := term)` bindings instantiate the
/// file's free parameters instead of giving each one a private atom.
#[derive(Debug, Clone)]
pub struct ImportDef {
    /// Name bound to the imported closed theorem.
    pub name: String,
    /// Source path, resolved relative to the current process directory.
    pub path: String,
    /// Parameter substitutions, in source order.
    pub bindings: Vec<ImportBinding>,
    /// One-based source line.
    pub line: usize,
}

/// One `import` parameter substitution (`param := term`).
#[derive(Debug, Clone)]
pub struct ImportBinding {
    /// Free parameter name of the imported file.
    pub name: String,
    /// Caller term bound to that parameter.
    pub expr: TermExpr,
    /// Normalize the binding with a checked beta equality before replay.
    pub beta: bool,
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
    /// `exists_intro(p, x, @p_x)`
    ExistsIntro {
        pred: TermExpr,
        witness: TermExpr,
        proof: String,
    },
    /// `assume_exists(@exists_p, x)`
    AssumeExists { exists: String, param: TermExpr },
    /// `unfold_exists(@p_x, @exists_p, x)`
    UnfoldExists {
        target: String,
        exists: String,
        param: TermExpr,
    },
    /// `deduct_hyp(@proof, @hypothesis)`
    DeductHyp { thm: String, hypothesis: String },
    /// `ex_elim_infer(x, q, @exists_p, @p_x_imp_q)`
    ExElimInfer {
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
    /// `generalize_as(p, x, @thm)`
    GeneralizeAs {
        pred: TermExpr,
        param: TermExpr,
        thm: String,
    },
    /// `inst(@forall_p, x)`
    Inst { univ: String, x: TermExpr },
    /// `normalize(@thm)`
    Normalize { target: String },
    /// `normalize_term_eq(term)`; at most 10,000 beta contractions.
    NormalizeTermEq { term: TermExpr },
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
            Call::ExistsIntro { .. } => "exists_intro",
            Call::AssumeExists { .. } => "assume_exists",
            Call::UnfoldExists { .. } => "unfold_exists",
            Call::DeductHyp { .. } => "deduct_hyp",
            Call::ExElimInfer { .. } => "ex_elim_infer",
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
            Call::GeneralizeAs { .. } => "generalize_as",
            Call::Inst { .. } => "inst",
            Call::Normalize { .. } => "normalize",
            Call::NormalizeTermEq { .. } => "normalize_term_eq",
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
    /// Whether the script opted into classical reasoning with a top-of-file
    /// `classical` declaration.
    ///
    /// Without it the executor rejects `ax_lem` and any import that depends on
    /// classical axioms, so a constructive file cannot silently become
    /// classical.
    pub classical: bool,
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
    let mut seen_statement = false;

    for (index, raw_line) in source.lines().enumerate() {
        let line_no = index + 1;
        let line = strip_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }

        let (first, rest) = split_first_word(line);
        if first.eq_ignore_ascii_case("classical") {
            if !rest.is_empty() {
                return Err(ParseError {
                    line: line_no,
                    message: "`classical` takes no arguments".to_owned(),
                });
            }
            if seen_statement {
                return Err(ParseError {
                    line: line_no,
                    message: "`classical` must be the first statement in the file".to_owned(),
                });
            }
            if script.classical {
                return Err(ParseError {
                    line: line_no,
                    message: "duplicate `classical` declaration".to_owned(),
                });
            }
            script.classical = true;
            continue;
        }
        seen_statement = true;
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
    let after_eq = rest[eq_index + 1..].trim();
    let Some(quoted) = after_eq.strip_prefix('"') else {
        return Err(ParseError {
            line,
            message: "import path must be a quoted string".to_owned(),
        });
    };
    let Some(close) = quoted.find('"') else {
        return Err(ParseError {
            line,
            message: "unterminated import path string".to_owned(),
        });
    };
    let path = &quoted[..close];
    if path.is_empty() || path.contains('\0') {
        return Err(ParseError {
            line,
            message: "import path cannot be empty".to_owned(),
        });
    }
    let tail = quoted[close + 1..].trim();
    let bindings = if tail.is_empty() {
        Vec::new()
    } else {
        parse_import_bindings(tail, line)?
    };
    Ok(ImportDef {
        name: name.to_owned(),
        path: path.to_owned(),
        bindings,
        line,
    })
}

/// Parses the optional `(param := term, ...)` suffix of an `import` line.
fn parse_import_bindings(tail: &str, line: usize) -> Result<Vec<ImportBinding>, ParseError> {
    if !tail.starts_with('(') {
        return Err(ParseError {
            line,
            message: format!("expected `(param := term, ...)` after the import path, got `{tail}`"),
        });
    }
    let Some(close) = matching_paren(tail) else {
        return Err(ParseError {
            line,
            message: "unclosed `(` in import parameter list".to_owned(),
        });
    };
    let trailing = tail[close + 1..].trim();
    if !trailing.is_empty() {
        return Err(ParseError {
            line,
            message: format!("unexpected trailing input `{trailing}` after import parameters"),
        });
    }
    let mut bindings: Vec<ImportBinding> = Vec::new();
    for part in split_args(&tail[1..close], line)? {
        let Some(colon_eq) = find_top_level_assign(part) else {
            return Err(ParseError {
                line,
                message: format!("expected `param := term` in import binding `{part}`"),
            });
        };
        let name = part[..colon_eq].trim();
        if !is_identifier(name) {
            return Err(ParseError {
                line,
                message: format!("invalid import parameter name `{name}`"),
            });
        }
        if bindings.iter().any(|binding| binding.name == name) {
            return Err(ParseError {
                line,
                message: format!("duplicate import parameter `{name}`"),
            });
        }
        let expr_src = part[colon_eq + 2..].trim();
        if expr_src.is_empty() {
            return Err(ParseError {
                line,
                message: format!("missing term for import parameter `{name}`"),
            });
        }
        let beta = expr_src.starts_with("beta(") && expr_src.ends_with(')');
        let inner = if beta {
            &expr_src[5..expr_src.len() - 1]
        } else {
            expr_src
        };
        let expr = parse_term_at(inner, line, &format!("in import parameter `{name}`"))?;
        bindings.push(ImportBinding {
            name: name.to_owned(),
            expr,
            beta,
        });
    }
    if bindings.is_empty() {
        return Err(ParseError {
            line,
            message: "empty import parameter list".to_owned(),
        });
    }
    Ok(bindings)
}

/// Finds the first `:=` outside parentheses.
fn find_top_level_assign(source: &str) -> Option<usize> {
    let bytes = source.as_bytes();
    let mut depth = 0i32;
    let mut index = 0usize;
    while index + 1 < bytes.len() {
        match bytes[index] {
            b'(' => depth += 1,
            b')' => depth -= 1,
            b':' if depth == 0 && bytes[index + 1] == b'=' => return Some(index),
            _ => {}
        }
        index += 1;
    }
    None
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
        "assume_exists" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::AssumeExists {
                exists: step_reference(args[0], line)?,
                param: parse_term_at(args[1], line, "eigenparameter of `assume_exists`")?,
            })
        }
        "unfold_exists" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::UnfoldExists {
                target: step_reference(args[0], line)?,
                exists: step_reference(args[1], line)?,
                param: parse_term_at(args[2], line, "witness of `unfold_exists`")?,
            })
        }
        "deduct_hyp" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::DeductHyp {
                thm: step_reference(args[0], line)?,
                hypothesis: step_reference(args[1], line)?,
            })
        }
        "ex_elim_infer" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::ExElimInfer {
                param: parse_term_at(args[0], line, "eigenparameter of `ex_elim_infer`")?,
                conclusion: parse_term_at(args[1], line, "conclusion of `ex_elim_infer`")?,
                exists: step_reference(args[2], line)?,
                body: step_reference(args[3], line)?,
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
        "exists_intro" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::ExistsIntro {
                pred: parse_term_at(args[0], line, "predicate of `exists_intro`")?,
                witness: parse_term_at(args[1], line, "witness of `exists_intro`")?,
                proof: step_reference(args[2], line)?,
            })
        }
        "generalize" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::Generalize {
                param: parse_term_at(args[0], line, "parameter of `generalize`")?,
                thm: step_reference(args[1], line)?,
            })
        }
        "generalize_as" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::GeneralizeAs {
                pred: parse_term_at(args[0], line, "predicate of `generalize_as`")?,
                param: parse_term_at(args[1], line, "parameter of `generalize_as`")?,
                thm: step_reference(args[2], line)?,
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
        "normalize_term_eq" => {
            require_arity(rule, args, arity, line)?;
            Ok(Call::NormalizeTermEq {
                term: parse_term_at(args[0], line, "term of `normalize_term_eq`")?,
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
    // `@lib::lemma` addresses a step exported by `import lib = "..."`.
    if !is_qualified_name(name) {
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

/// An identifier that may be qualified by import segments, e.g. `lib::lemma`.
///
/// Only step references and term references use this form; defining a step or
/// term still requires a plain identifier, because the import namespace is the
/// only way to synthesize a prefix.
fn is_qualified_name(name: &str) -> bool {
    !name.is_empty() && name.split("::").all(is_identifier)
}

// ---------------------------------------------------------------------------
// execution
// ---------------------------------------------------------------------------

/// A checked step, with its resulting proposition.
///
/// Steps replayed from an import keep their `NAME::` prefix; an import that a
/// previous import in the same run already checked is listed with an
/// `import/cached/` rule prefix instead of being replayed.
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
///
/// `steps` is the full trace, so it includes steps replayed from imports and
/// steps reused from the per-run import cache; `steps.len()` is the trace size,
/// not the number of rules the kernel actually ran in this process.
#[derive(Debug, Clone)]
pub struct Execution {
    /// All checked steps, in order.
    pub steps: Vec<ExecutedStep>,
    /// The last step's theorem; always closed.
    pub conclusion: Thm,
    /// Exact primitive-only provenance; absent when imports or macros occur.
    pub proof_dag: Option<ProofDag>,
}

/// Auditing metadata for a checked primitive-only script; not a proof certificate.
#[derive(Debug, Clone)]
pub struct ProofDag {
    /// Nodes in source order; parents are zero-based indices into this vector.
    pub nodes: Vec<ProofDagNode>,
    /// Index of the final checked conclusion.
    pub root: usize,
    /// Names visible to importers, mapped to exact derivation nodes.
    pub exports: HashMap<String, usize>,
}

/// One primitive theorem application and its explicit theorem inputs.
#[derive(Debug, Clone)]
pub struct ProofDagNode {
    /// Source-level theorem name.
    pub name: String,
    /// Primitive kernel rule.
    pub rule: String,
    /// Ordered theorem input indices.
    pub parents: Vec<usize>,
    /// Whether this derivation has no open assumptions.
    pub closed: bool,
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
    let mut cache = HashMap::new();
    let mut scope = AtomScope::top();
    let top = World {
        key: "top",
        tag: "top",
    };
    let result = run_script(script, kernel, &mut cache, base_dir, &mut scope, 0, top)?;
    let proof_dag = result.proof_dag;
    Ok(Execution {
        steps: result.steps,
        conclusion: result.conclusion,
        proof_dag,
    })
}

/// A long-lived checking session.
///
/// A [`Session`] owns one [`Kernel`] plus one import cache, so the two things
/// that make repeated checking expensive amortize across scripts:
///
/// * an import that a previous script already checked is copied into the trace
///   instead of being replayed (the cache key is path + content digest +
///   substitution vector, so *unbound* imports are shared freely).
///
/// Every script still gets a fresh [`AtomScope`] and a parameter frame, so one
/// script's free parameters can never be pinned by another script's sorts.
/// Replays are shared only because private atoms are canonical per module
/// content digest, which makes the reused terms *identical* rather than merely
/// equal statements.  Nothing about the trust model changes: a session produces
/// theorems the kernel derived in this process.
#[derive(Default)]
pub struct Session {
    kernel: Kernel,
    cache: HashMap<ImportKey, CachedImport>,
}

impl Session {
    /// A session over a fresh kernel.
    pub fn new() -> Self {
        Self {
            kernel: Kernel::new(),
            cache: HashMap::new(),
        }
    }

    /// A session whose kernel has GVN enabled.
    pub fn with_gvn() -> Self {
        let mut kernel = Kernel::new();
        kernel.enable_gvn();
        Self {
            kernel,
            cache: HashMap::new(),
        }
    }

    /// The session kernel, e.g. for `rpn` / `pretty` / GVN statistics.
    pub fn kernel(&self) -> &Kernel {
        &self.kernel
    }

    /// The session kernel, mutably.
    pub fn kernel_mut(&mut self) -> &mut Kernel {
        &mut self.kernel
    }

    /// Checks one script in this session.
    pub fn check(&mut self, script: &Script, base_dir: &Path) -> Result<Execution, ExecError> {
        let mut scope = AtomScope::top();
        let frame = self.kernel.begin_frame();
        let top = World {
            key: "top",
            tag: "top",
        };
        let outcome = run_script(
            script,
            &mut self.kernel,
            &mut self.cache,
            base_dir,
            &mut scope,
            0,
            top,
        );
        self.kernel.end_frame(frame);
        let result = outcome?;
        let proof_dag = result.proof_dag;
        Ok(Execution {
            steps: result.steps,
            conclusion: result.conclusion,
            proof_dag,
        })
    }

    /// Number of imports cached in this session.
    pub fn cached_imports(&self) -> usize {
        self.cache.len()
    }
}

/// One import's DAG contribution: alias, nested graph, trace length and the
/// exported evidence steps with their parent lists.
type ImportDag = (
    String,
    Option<ProofDag>,
    usize,
    Vec<(String, Vec<Vec<usize>>)>,
);

fn primitive_proof_dag(
    script: &Script,
    steps: &[ExecutedStep],
    imports: &[ImportDag],
    dynamic: &[Option<Vec<Vec<Option<usize>>>>],
) -> Option<ProofDag> {
    if imports.len() != script.imports.len() || steps.is_empty() {
        return None;
    }
    let mut names = HashMap::new();
    let mut nodes = Vec::new();
    let mut offset = 0;
    let mut last = None;
    for (alias, imported, trace_len, evidence) in imports {
        for (name, parents) in evidence {
            if parents.is_empty() {
                return None;
            }
            let base = nodes.len();
            for (index, local) in parents.iter().enumerate() {
                let checked = steps.get(offset)?;
                let expected = if parents.len() == 1 {
                    format!("{alias}::{name}")
                } else {
                    format!("{alias}::{name}#{}", index + 1)
                };
                if checked.name != expected || local.iter().any(|p| *p >= index) {
                    return None;
                }
                nodes.push(ProofDagNode {
                    name: checked.name.clone(),
                    rule: checked.rule.clone(),
                    parents: local.iter().map(|p| base + p).collect(),
                    closed: checked.hypotheses.is_empty(),
                });
                offset += 1;
            }
            names.insert(format!("{alias}::{name}"), nodes.len() - 1);
        }
        let graph = imported.as_ref()?;
        let base = nodes.len();
        for node in &graph.nodes {
            nodes.push(ProofDagNode {
                name: format!("{}::{}", alias, node.name),
                rule: node.rule.clone(),
                parents: node.parents.iter().map(|p| base + p).collect(),
                closed: node.closed,
            });
        }
        for (name, id) in &graph.exports {
            names.insert(format!("{}::{}", alias, name), base + id);
        }
        names.insert(alias.clone(), base + graph.root);
        last = Some(base + graph.root);
        offset += trace_len;
    }
    if dynamic.len() != script.steps.len() {
        return None;
    }
    for (source, local_parents) in script.steps.iter().zip(dynamic) {
        if matches!(
            source.call,
            Call::NormalizeTermEq { .. }
                | Call::Normalize { .. }
                | Call::FoldPred { .. }
                | Call::UnfoldPred { .. }
                | Call::UnfoldExists { .. }
                | Call::Inst { .. }
                | Call::Generalize { .. }
                | Call::GeneralizeAs { .. }
                | Call::ExistsIntro { .. }
        ) {
            let external = match &source.call {
                Call::Normalize { target }
                | Call::FoldPred { target, .. }
                | Call::UnfoldPred { target, .. }
                | Call::UnfoldExists { target, .. } => Some(*names.get(target)?),
                Call::Inst { univ, .. } => Some(*names.get(univ)?),
                Call::Generalize { thm, .. } | Call::GeneralizeAs { thm, .. } => {
                    Some(*names.get(thm)?)
                }
                Call::ExistsIntro { proof, .. } => Some(*names.get(proof)?),
                _ => None,
            };
            let parents = local_parents.as_ref()?;
            if parents.is_empty() {
                return None;
            }
            let base = nodes.len();
            for (index, local) in parents.iter().enumerate() {
                let checked = steps.get(offset)?;
                let expected = if parents.len() == 1 {
                    source.name.clone()
                } else {
                    format!("{}#{}", source.name, index + 1)
                };
                if checked.name != expected || local.iter().flatten().any(|p| *p >= index) {
                    return None;
                }
                let resolved = local
                    .iter()
                    .map(|p| match p {
                        Some(id) => Some(base + id),
                        None => external,
                    })
                    .collect::<Option<Vec<_>>>()?;
                nodes.push(ProofDagNode {
                    name: checked.name.clone(),
                    rule: checked.rule.clone(),
                    parents: resolved,
                    closed: checked.hypotheses.is_empty(),
                });
                offset += 1;
            }
            let id = nodes.len() - 1;
            names.insert(source.name.clone(), id);
            last = Some(id);
            continue;
        }
        // These templates mirror the exact primitive sequences in macros.rs.
        // Verify names and rules against the actual checked trace; never infer
        // theorem identity from an equal proposition or equal Thm value.
        let macro_parts: Option<Vec<(&str, Vec<usize>)>> = match &source.call {
            Call::IffIntro { forward, backward } => {
                let f = *names.get(forward)?;
                let b = *names.get(backward)?;
                let base = nodes.len();
                Some(vec![
                    ("ax_iff_intro", vec![]),
                    ("mp", vec![f, base]),
                    ("mp", vec![b, base + 1]),
                ])
            }
            Call::Weaken { thm, .. } => {
                let input = *names.get(thm)?;
                let base = nodes.len();
                Some(vec![("ax_imp_1", vec![]), ("mp", vec![input, base])])
            }
            Call::InstantiateMp { univ, .. } => {
                let input = *names.get(univ)?;
                let base = nodes.len();
                Some(vec![("ax_forall_inst", vec![]), ("mp", vec![input, base])])
            }
            Call::UnfoldPhi { target, .. } | Call::UnfoldI { target, .. } => {
                let input = *names.get(target)?;
                let base = nodes.len();
                let rule = if matches!(source.call, Call::UnfoldPhi { .. }) {
                    "ax_Phi"
                } else {
                    "ax_I"
                };
                Some(vec![(rule, vec![]), ("rewrite", vec![base, input])])
            }
            Call::Exfalso { falsity, .. } => {
                let input = *names.get(falsity)?;
                let base = nodes.len();
                Some(vec![("ax_false_elim", vec![]), ("mp", vec![input, base])])
            }
            Call::AssumeExists { .. } => Some(vec![("assume", vec![])]),
            Call::DeductHyp { thm, .. } => {
                let input = *names.get(thm)?;
                Some(vec![("deduct", vec![input])])
            }
            Call::ExElimInfer { exists, body, .. } => {
                let e = *names.get(exists)?;
                let b = *names.get(body)?;
                Some(vec![("ex_elim", vec![e, b])])
            }
            Call::Deduct2 { thm, .. } => {
                let input = *names.get(thm)?;
                let base = nodes.len();
                Some(vec![("deduct", vec![input]), ("deduct", vec![base])])
            }
            Call::DeductMp {
                premise,
                implication,
                ..
            } => {
                let p = *names.get(premise)?;
                let i = *names.get(implication)?;
                let base = nodes.len();
                Some(vec![("mp", vec![p, i]), ("deduct", vec![base])])
            }
            Call::NatInd { base, step, .. } => {
                let initial = *names.get(base)?;
                let induction = *names.get(step)?;
                let node = nodes.len();
                Some(vec![
                    ("ax_nat_ind", vec![]),
                    ("mp", vec![initial, node]),
                    ("mp", vec![induction, node + 1]),
                ])
            }
            Call::RewriteThenMp {
                eq,
                premise,
                implication,
            } => {
                let e = *names.get(eq)?;
                let p = *names.get(premise)?;
                let i = *names.get(implication)?;
                let base = nodes.len();
                Some(vec![("rewrite", vec![e, p]), ("mp", vec![base, i])])
            }
            _ => None,
        };
        if let Some(parts) = macro_parts {
            let part_count = parts.len();
            for (index, (rule, parents)) in parts.into_iter().enumerate() {
                let checked = steps.get(offset)?;
                let expected = if part_count == 1 {
                    source.name.clone()
                } else {
                    format!("{}#{}", source.name, index + 1)
                };
                if checked.name != expected || checked.rule != rule {
                    return None;
                }
                nodes.push(ProofDagNode {
                    name: checked.name.clone(),
                    rule: rule.to_owned(),
                    parents,
                    closed: checked.hypotheses.is_empty(),
                });
                offset += 1;
            }
            let id = nodes.len() - 1;
            names.insert(source.name.clone(), id);
            last = Some(id);
            continue;
        }
        let checked = steps.get(offset)?;
        if source.name != checked.name || source.call.rule_name() != checked.rule {
            return None;
        }
        let refs: Vec<&str> = match &source.call {
            Call::Axiom { .. } | Call::Assume { .. } => vec![],
            Call::Mp { ante, imp } => vec![ante, imp],
            Call::Congr { eq, .. } | Call::CongrFun { eq, .. } => vec![eq],
            Call::Rewrite { eq, target } | Call::RewriteAt { eq, target, .. } => vec![eq, target],
            Call::ForallIntro { thm, .. } | Call::Deduct { thm, .. } => vec![thm],
            Call::ExElimInfer { exists, body, .. } | Call::ExElim { exists, body, .. } => {
                vec![exists, body]
            }
            Call::AssumeExists { exists, .. } => vec![exists],
            Call::ExistsIntro { proof, .. } => vec![proof],
            _ => return None,
        };
        let parents = refs
            .iter()
            .map(|name| names.get(*name).copied())
            .collect::<Option<Vec<_>>>()?;
        let id = nodes.len();
        nodes.push(ProofDagNode {
            name: source.name.clone(),
            rule: checked.rule.clone(),
            parents,
            closed: checked.hypotheses.is_empty(),
        });
        names.insert(source.name.clone(), id);
        last = Some(id);
        offset += 1;
    }
    if offset != steps.len() {
        return None;
    }
    Some(ProofDag {
        root: last?,
        nodes,
        exports: names,
    })
}

const MAX_IMPORT_DEPTH: usize = 32;

/// Everything one script file produces.
///
/// The public [`Execution`] only carries the trace and the final theorem;
/// imports additionally need the named theorems, term definitions and the
/// private parameter atoms of the file they replayed.
#[derive(Debug, Clone)]
struct RunResult {
    /// Checked steps in order, including nested imports.
    steps: Vec<ExecutedStep>,
    /// The file's final theorem (always closed).
    conclusion: Thm,
    /// Every named theorem of the file, including nested import conclusions
    /// (`b`) and the steps those imports exported (`b::x`).
    thms: HashMap<String, Thm>,
    /// Every `term` definition plus every imported term alias.
    terms: HashMap<String, TermId>,
    /// Free parameters the file's private scope resolved, whether to a fresh
    /// atom (`a@lib`) or to an import substitution.
    atoms: HashMap<String, TermId>,
    /// Whether this derivation (transitively, including its imports) used a
    /// classical axiom.  Importers without a `classical` declaration are
    /// rejected when this is set.
    uses_classical: bool,
    /// Exact primitive provenance, absent if any macro was encountered.
    proof_dag: Option<ProofDag>,
}

/// One import already checked earlier in this run.
#[derive(Debug, Clone)]
struct CachedImport {
    /// The exact source bytes the result was produced from.  A digest equality
    /// is checked first for speed; comparing the text as well means a hash
    /// collision can only cost a replay, never bind a theorem proved from
    /// different text.
    source: String,
    result: RunResult,
}

/// Identity of a checked import inside one run.
///
/// Content is folded in so an edit between two imports of the same path can
/// never alias; the substitutions are part of the key because they change the
/// resulting theorem.  The cache never leaves the process.
#[derive(Debug, PartialEq, Eq, Hash)]
struct ImportKey {
    path: PathBuf,
    digest: u64,
    bindings: Vec<(String, TermId)>,
}

fn source_digest(source: &str) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    source.hash(&mut hasher);
    hasher.finish()
}

/// The canonical namespace one elaboration runs in.
///
/// `key` must be deterministic for the same input — a module's content digest,
/// or `top` for a script — because binder atoms are minted per `(key, index)`
/// and replay determinism is what lets a session share an import across
/// scripts.  `tag` is only for trace output.
#[derive(Clone, Copy)]
struct World<'a> {
    key: &'a str,
    tag: &'a str,
}

/// Runs one script (or one import replay) inside its own world.
fn run_script(
    script: &Script,
    kernel: &mut Kernel,
    cache: &mut HashMap<ImportKey, CachedImport>,
    base_dir: &Path,
    scope: &mut AtomScope,
    depth: usize,
    world: World<'_>,
) -> Result<RunResult, ExecError> {
    kernel.begin_world(world.key, world.tag);
    let result = run_script_inner(script, kernel, cache, base_dir, scope, depth, world);
    kernel.end_world();
    result
}

fn run_script_inner(
    script: &Script,
    kernel: &mut Kernel,
    cache: &mut HashMap<ImportKey, CachedImport>,
    base_dir: &Path,
    scope: &mut AtomScope,
    depth: usize,
    _world: World<'_>,
) -> Result<RunResult, ExecError> {
    if depth > MAX_IMPORT_DEPTH {
        return Err(ExecError {
            line: 1,
            step: None,
            message: format!("import nesting exceeds {MAX_IMPORT_DEPTH} levels"),
            completed: 0,
        });
    }
    let mut uses_classical = false;
    let mut term_env: HashMap<String, TermId> = HashMap::new();
    for def in &script.terms {
        let term =
            term_text::intern_scoped(kernel, &term_env, scope, &def.expr).map_err(|message| {
                ExecError {
                    line: def.line,
                    step: Some(format!("term ${}", def.name)),
                    message,
                    completed: 0,
                }
            })?;
        term_env.insert(def.name.clone(), term);
    }

    let mut thm_env: HashMap<String, Thm> = HashMap::new();
    let mut executed = Vec::with_capacity(script.imports.len() + script.steps.len());
    let mut import_graphs = Vec::with_capacity(script.imports.len());
    for import in &script.imports {
        let import_path = base_dir.join(&import.path);
        let source = std::fs::read_to_string(&import_path).map_err(|err| ExecError {
            line: import.line,
            step: Some(format!("import {}", import.name)),
            message: format!("cannot read imported proof `{}`: {err}", import.path),
            completed: executed.len(),
        })?;

        // Substitutions are written in the *importing* file, so they resolve in
        // the importing scope and may name its parameters or `$terms`.
        let mut bindings: Vec<(String, TermId)> = Vec::with_capacity(import.bindings.len());
        let mut beta_proofs = Vec::new();
        for binding in &import.bindings {
            let step_name = format!("import {}", import.name);
            if kernel.is_constant_name(&binding.name) {
                return Err(ExecError {
                    line: import.line,
                    step: Some(step_name),
                    message: format!(
                        "cannot bind the reserved constant `{}`; only free parameters of the imported proof may be bound",
                        binding.name
                    ),
                    completed: executed.len(),
                });
            }
            let term = term_text::intern_scoped(kernel, &term_env, scope, &binding.expr).map_err(
                |message| ExecError {
                    line: import.line,
                    step: Some(step_name),
                    message: format!("import parameter `{}`: {message}", binding.name),
                    completed: executed.len(),
                },
            )?;
            let term = if binding.beta {
                let (expansion, parents) = macros::normalize_term_eq_traced(kernel, term, 10_000)
                    .map_err(|message| ExecError {
                    line: import.line,
                    step: Some(format!("import {}", import.name)),
                    message: format!(
                        "beta import parameter `{}`: {message} (failure is not sort-atomic)",
                        binding.name
                    ),
                    completed: executed.len(),
                })?;
                let equation = expansion.result();
                let (_, args) = kernel
                    .as_app(equation.prop())
                    .expect("normalization returns equality");
                let normal = args[1];
                beta_proofs.push((format!("__beta_{}", binding.name), expansion, parents));
                normal
            } else {
                term
            };
            bindings.push((binding.name.clone(), term));
        }

        let canonical = std::fs::canonicalize(&import_path).unwrap_or_else(|_| import_path.clone());
        let mut key_bindings = bindings.clone();
        key_bindings.sort_by(|left, right| left.0.cmp(&right.0));
        let key = ImportKey {
            path: canonical,
            digest: source_digest(&source),
            bindings: key_bindings,
        };

        // A diamond import reuses the theorem values already checked in this
        // kernel.  Nothing is deserialized and no rule is skipped: the cached
        // `Thm`s were produced by this very kernel earlier in this run.
        let cached = cache
            .get(&key)
            .and_then(|cached| (cached.source == source).then(|| cached.result.clone()));
        let (imported, replayed) = match cached {
            Some(result) => (result, false),
            None => {
                let imported_script = parse_script(&source).map_err(|err| ExecError {
                    line: import.line,
                    step: Some(format!("import {}", import.name)),
                    message: format!("cannot parse imported proof `{}`: {err}", import.path),
                    completed: executed.len(),
                })?;
                let module_key = format!("{:016x}", source_digest(&source));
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
                let result = run_script(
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
                    completed: executed.len(),
                })?;
                let unused = import_scope.unused_substitutions();
                if !unused.is_empty() {
                    return Err(ExecError {
                        line: import.line,
                        step: Some(format!("import {}", import.name)),
                        message: format!(
                            "import of `{}` binds {}, but that is not a free parameter of the imported proof",
                            import.path,
                            unused.iter().map(|name| format!("`{name}`")).collect::<Vec<_>>().join(", ")
                        ),
                        completed: executed.len(),
                    });
                }
                cache.insert(
                    key,
                    CachedImport {
                        source: source.clone(),
                        result: result.clone(),
                    },
                );
                (result, true)
            }
        };

        let mut beta_graphs = Vec::new();
        for (name, expansion, parents) in beta_proofs {
            if imported.thms.contains_key(&name) {
                return Err(ExecError {
                    line: import.line,
                    step: Some(format!("import {}", import.name)),
                    message: format!("beta evidence name `{name}` conflicts with imported theorem"),
                    completed: executed.len(),
                });
            }
            let evidence = expansion.result();
            let length = expansion.calls.len();
            for (i, call) in expansion.calls.into_iter().enumerate() {
                executed.push(ExecutedStep {
                    name: if length == 1 {
                        format!("{}::{name}", import.name)
                    } else {
                        format!("{}::{name}#{}", import.name, i + 1)
                    },
                    rule: call.rule.to_owned(),
                    prop: call.thm.prop(),
                    hypotheses: kernel
                        .hypotheses(&call.thm)
                        .expect("local theorem")
                        .to_vec(),
                    line: import.line,
                });
            }
            thm_env.insert(format!("{}::{name}", import.name), evidence);
            beta_graphs.push((name, parents));
        }
        import_graphs.push((
            import.name.clone(),
            imported.proof_dag.clone(),
            imported.steps.len(),
            beta_graphs,
        ));
        let rule_prefix = if replayed { "import" } else { "import/cached" };
        for step in &imported.steps {
            executed.push(ExecutedStep {
                name: format!("{}::{}", import.name, step.name),
                rule: format!("{rule_prefix}/{}", step.rule),
                prop: step.prop,
                hypotheses: step.hypotheses.clone(),
                line: import.line,
            });
        }
        // P0: every named theorem of the file becomes addressable as
        // `@NAME::step`, not just the final one.  Open steps keep their
        // hypotheses, so the caller can discharge them with `deduct`.
        for (name, thm) in &imported.thms {
            thm_env.insert(format!("{}::{}", import.name, name), *thm);
        }
        // Term definitions and scoped parameters are namespaced the same way:
        // `$NAME::term` and `$NAME::param` (the latter is how a caller spells a
        // parameter that got a private atom).
        for (name, term) in &imported.terms {
            term_env.insert(format!("{}::{}", import.name, name), *term);
        }
        for (name, term) in &imported.atoms {
            term_env
                .entry(format!("{}::{}", import.name, name))
                .or_insert(*term);
        }
        if imported.uses_classical {
            if !script.classical {
                return Err(ExecError {
                    line: import.line,
                    step: Some(format!("import {}", import.name)),
                    message: format!(
                        "imported proof `{}` depends on classical axioms; add `classical` at the top of this file to import it",
                        import.path
                    ),
                    completed: executed.len(),
                });
            }
            uses_classical = true;
        }
        thm_env.insert(import.name.clone(), imported.conclusion);
    }
    let mut last_thm: Option<Thm> = script
        .imports
        .last()
        .and_then(|import| thm_env.get(&import.name).copied());

    let mut dynamic_parents = Vec::with_capacity(script.steps.len());
    for step in &script.steps {
        let parts = if let Call::NormalizeTermEq { term } = &step.call {
            (|| {
                let term = intern_term(kernel, &term_env, scope, term)?;
                let (expansion, parents) = macros::normalize_term_eq_traced(kernel, term, 10_000)?;
                dynamic_parents.push(Some(
                    parents
                        .into_iter()
                        .map(|p| p.into_iter().map(Some).collect())
                        .collect(),
                ));
                Ok(expansion_steps(expansion))
            })()
        } else if let Call::Normalize { target } = &step.call {
            (|| {
                let thm = lookup_thm(&thm_env, target)?;
                let (expansion, parents) = macros::normalize_traced(kernel, thm)?;
                dynamic_parents.push(Some(parents));
                Ok(expansion_steps(expansion))
            })()
        } else if let Call::ExistsIntro {
            pred,
            witness,
            proof,
        } = &step.call
        {
            (|| {
                let proof = lookup_thm(&thm_env, proof)?;
                let pred = intern_term(kernel, &term_env, scope, pred)?;
                let witness = intern_term(kernel, &term_env, scope, witness)?;
                let (expansion, parents) =
                    macros::exists_intro_traced(kernel, pred, witness, proof)?;
                dynamic_parents.push(Some(parents));
                Ok(expansion_steps(expansion))
            })()
        } else if let Call::UnfoldExists {
            target,
            exists,
            param,
        } = &step.call
        {
            (|| {
                let target = lookup_thm(&thm_env, target)?;
                let exists = lookup_thm(&thm_env, exists)?;
                let param = intern_term(kernel, &term_env, scope, param)?;
                let (expansion, parents) =
                    macros::unfold_exists_traced(kernel, target, exists, param)?;
                dynamic_parents.push(Some(parents));
                Ok(expansion_steps(expansion))
            })()
        } else if let Call::FoldPred { target, pred, arg }
        | Call::UnfoldPred { target, pred, arg } = &step.call
        {
            (|| {
                let thm = lookup_thm(&thm_env, target)?;
                let pred = intern_term(kernel, &term_env, scope, pred)?;
                let arg = intern_term(kernel, &term_env, scope, arg)?;
                let (expansion, parents) = if matches!(step.call, Call::FoldPred { .. }) {
                    macros::fold_pred_traced(kernel, thm, pred, arg)?
                } else {
                    macros::unfold_pred_traced(kernel, thm, pred, arg)?
                };
                dynamic_parents.push(Some(parents));
                Ok(expansion_steps(expansion))
            })()
        } else if let Call::Inst { univ, x } = &step.call {
            (|| {
                let input = lookup_thm(&thm_env, univ)?;
                let x = intern_term(kernel, &term_env, scope, x)?;
                let (expansion, parents) = macros::inst_traced(kernel, input, x)?;
                dynamic_parents.push(Some(parents));
                Ok(expansion_steps(expansion))
            })()
        } else if let Call::GeneralizeAs { pred, param, thm } = &step.call {
            (|| {
                let input = lookup_thm(&thm_env, thm)?;
                let pred = intern_term(kernel, &term_env, scope, pred)?;
                let param = intern_term(kernel, &term_env, scope, param)?;
                let (expansion, parents) =
                    macros::generalize_as_traced(kernel, pred, param, input)?;
                dynamic_parents.push(Some(parents));
                Ok(expansion_steps(expansion))
            })()
        } else if let Call::Generalize { param, thm } = &step.call {
            (|| {
                let input = lookup_thm(&thm_env, thm)?;
                let param = intern_term(kernel, &term_env, scope, param)?;
                let (expansion, parents) = macros::generalize_traced(kernel, input, param)?;
                dynamic_parents.push(Some(parents));
                Ok(expansion_steps(expansion))
            })()
        } else {
            dynamic_parents.push(None);
            run_step(kernel, &term_env, scope, &thm_env, &step.call)
        }
        .map_err(|message| ExecError {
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
            if is_classical_axiom(&rule) {
                if !script.classical {
                    return Err(ExecError {
                        line: step.line,
                        step: Some(step.name.clone()),
                        message: format!(
                            "classical axiom `{rule}` requires `classical` at the top of the file"
                        ),
                        completed: executed.len(),
                    });
                }
                uses_classical = true;
            }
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
            term_text::intern_scoped(kernel, &term_env, scope, &check.expr).map_err(|message| {
                ExecError {
                    line: check.line,
                    step: None,
                    message,
                    completed: executed.len(),
                }
            })?;
        kernel.ensure_prop(expected).map_err(|err| ExecError {
            line: check.line,
            step: None,
            message: format!("check target: {err}"),
            completed: executed.len(),
        })?;
        if expected != conclusion.prop()
            && !equivalent_check_targets(kernel, expected, conclusion.prop())
        {
            let expected_pretty = display::pretty(kernel, expected);
            let proved_pretty = display::pretty(kernel, conclusion.prop());
            let message = if expected_pretty == proved_pretty {
                format!(
                    "check failed\n  expected: {expected_pretty}\n  proved:   {proved_pretty}\n  expected rpn: {}\n  proved rpn:   {}",
                    kernel.rpn(expected),
                    kernel.rpn(conclusion.prop()),
                )
            } else {
                format!("check failed\n  expected: {expected_pretty}\n  proved:   {proved_pretty}")
            };
            return Err(ExecError {
                line: check.line,
                step: None,
                message,
                completed: executed.len(),
            });
        }
    }

    let proof_dag = primitive_proof_dag(script, &executed, &import_graphs, &dynamic_parents);
    Ok(RunResult {
        steps: executed,
        conclusion,
        thms: thm_env,
        terms: term_env,
        atoms: scope.bindings().clone(),
        uses_classical,
        proof_dag,
    })
}

/// Compare check targets after opening corresponding quantifiers at the same
/// fresh parameter. Structurally matching applications are compared recursively;
/// a local combinator normal-form comparison is used only when a subtree shape
/// differs. Free-parameter identity must match before any conversion fallback.
fn equivalent_check_targets(kernel: &mut Kernel, expected: TermId, proved: TermId) -> bool {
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

/// Normalize one flat application spine at a time. `macros::normal_form` also
/// contracts redexes nested in its function and argument terms.
fn normal_form_term(kernel: &mut Kernel, term: TermId) -> Option<TermId> {
    let (head, args) = kernel.as_app(term)?;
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

fn run_step(
    kernel: &mut Kernel,
    term_env: &HashMap<String, TermId>,
    scope: &mut AtomScope,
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
            let arg = intern_term(kernel, term_env, scope, arg)?;
            let thm = kernel
                .congr(equation, arg)
                .map_err(|err| format!("congr: {err}"))?;
            Ok(vec![("congr".to_owned(), thm)])
        }
        Call::CongrFun { eq, function } => {
            let equation = lookup_thm(thm_env, eq)?;
            let function = intern_term(kernel, term_env, scope, function)?;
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
            let pred = intern_term(kernel, term_env, scope, pred)?;
            let param = intern_term(kernel, term_env, scope, param)?;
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
            let pred = intern_term(kernel, term_env, scope, pred)?;
            let param = intern_term(kernel, term_env, scope, param)?;
            let conclusion = intern_term(kernel, term_env, scope, conclusion)?;
            let exists = lookup_thm(thm_env, exists)?;
            let body = lookup_thm(thm_env, body)?;
            let result = kernel
                .ex_elim(pred, param, conclusion, exists, body)
                .map_err(|err| format!("ex_elim: {err}"))?;
            Ok(vec![("ex_elim".to_owned(), result)])
        }
        Call::AssumeExists { exists, param } => {
            let exists = lookup_thm(thm_env, exists)?;
            let param = intern_term(kernel, term_env, scope, param)?;
            let expansion = macros::assume_exists(kernel, exists, param)
                .map_err(|err| format!("assume_exists: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::ExElimInfer {
            param,
            conclusion,
            exists,
            body,
        } => {
            let param = intern_term(kernel, term_env, scope, param)?;
            let conclusion = intern_term(kernel, term_env, scope, conclusion)?;
            let exists = lookup_thm(thm_env, exists)?;
            let body = lookup_thm(thm_env, body)?;
            let expansion = macros::ex_elim_infer(kernel, param, conclusion, exists, body)
                .map_err(|err| format!("ex_elim_infer: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::ExistsIntro {
            pred,
            witness,
            proof,
        } => {
            let pred = intern_term(kernel, term_env, scope, pred)?;
            let witness = intern_term(kernel, term_env, scope, witness)?;
            let proof = lookup_thm(thm_env, proof)?;
            let expansion = macros::exists_intro(kernel, pred, witness, proof)
                .map_err(|err| format!("exists_intro: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::UnfoldExists {
            target,
            exists,
            param,
        } => {
            let target = lookup_thm(thm_env, target)?;
            let exists = lookup_thm(thm_env, exists)?;
            let param = intern_term(kernel, term_env, scope, param)?;
            let expansion = macros::unfold_exists(kernel, target, exists, param)
                .map_err(|err| format!("unfold_exists: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::DeductHyp { thm, hypothesis } => {
            let proof = lookup_thm(thm_env, thm)?;
            let hypothesis = lookup_thm(thm_env, hypothesis)?;
            let expansion = macros::deduct_hyp(kernel, proof, hypothesis)
                .map_err(|err| format!("deduct_hyp: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::Assume { prop } => {
            let prop = intern_term(kernel, term_env, scope, prop)?;
            let thm = kernel
                .assume(prop)
                .map_err(|err| format!("assume: {err}"))?;
            Ok(vec![("assume".to_owned(), thm)])
        }
        Call::Deduct { thm, hypothesis } => {
            let proof = lookup_thm(thm_env, thm)?;
            let hypothesis = intern_term(kernel, term_env, scope, hypothesis)?;
            let result = kernel
                .deduct(proof, hypothesis)
                .map_err(|err| format!("deduct: {err}"))?;
            Ok(vec![("deduct".to_owned(), result)])
        }
        Call::NatInd { pred, base, step } => {
            let pred = intern_term(kernel, term_env, scope, pred)?;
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
            let proposition = intern_term(kernel, term_env, scope, proposition)?;
            let expansion =
                macros::weaken(kernel, thm, proposition).map_err(|err| format!("weaken: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::UnfoldPred { target, pred, arg } => {
            let target = lookup_thm(thm_env, target)?;
            let pred = intern_term(kernel, term_env, scope, pred)?;
            let arg = intern_term(kernel, term_env, scope, arg)?;
            let expansion = macros::unfold_pred(kernel, target, pred, arg)
                .map_err(|err| format!("unfold_pred: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::FoldPred { target, pred, arg } => {
            let target = lookup_thm(thm_env, target)?;
            let pred = intern_term(kernel, term_env, scope, pred)?;
            let arg = intern_term(kernel, term_env, scope, arg)?;
            let expansion = macros::fold_pred(kernel, target, pred, arg)
                .map_err(|err| format!("fold_pred: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::GeneralizeAs { pred, param, thm } => {
            let input = lookup_thm(thm_env, thm)?;
            let pred = intern_term(kernel, term_env, scope, pred)?;
            let param = intern_term(kernel, term_env, scope, param)?;
            let expansion = macros::generalize_as(kernel, pred, param, input)
                .map_err(|err| format!("generalize_as: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::Generalize { param, thm } => {
            let thm = lookup_thm(thm_env, thm)?;
            let param = intern_term(kernel, term_env, scope, param)?;
            let expansion = macros::generalize(kernel, thm, param)
                .map_err(|err| format!("generalize: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::Inst { univ, x } => {
            let univ = lookup_thm(thm_env, univ)?;
            let x = intern_term(kernel, term_env, scope, x)?;
            let expansion = macros::inst(kernel, univ, x).map_err(|err| format!("inst: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::Normalize { target } => {
            let target = lookup_thm(thm_env, target)?;
            let expansion =
                macros::normalize(kernel, target).map_err(|err| format!("normalize: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::NormalizeTermEq { term } => {
            let term = intern_term(kernel, term_env, scope, term)?;
            let expansion = macros::normalize_term_eq(kernel, term, 10_000)
                .map_err(|err| format!("normalize_term_eq: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::InstantiateMp { univ, pred, x } => {
            let univ = lookup_thm(thm_env, univ)?;
            let pred = intern_term(kernel, term_env, scope, pred)?;
            let x = intern_term(kernel, term_env, scope, x)?;
            let expansion = macros::instantiate_mp(kernel, univ, pred, x)
                .map_err(|err| format!("instantiate_mp: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::UnfoldPhi { target, f, g, h, x } => {
            let target = lookup_thm(thm_env, target)?;
            let f = intern_term(kernel, term_env, scope, f)?;
            let g = intern_term(kernel, term_env, scope, g)?;
            let h = intern_term(kernel, term_env, scope, h)?;
            let x = intern_term(kernel, term_env, scope, x)?;
            let expansion = macros::unfold_phi(kernel, target, f, g, h, x)
                .map_err(|err| format!("unfold_phi: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::UnfoldI { target, x } => {
            let target = lookup_thm(thm_env, target)?;
            let x = intern_term(kernel, term_env, scope, x)?;
            let expansion =
                macros::unfold_i(kernel, target, x).map_err(|err| format!("unfold_i: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::Exfalso {
            falsity,
            proposition,
        } => {
            let falsity = lookup_thm(thm_env, falsity)?;
            let proposition = intern_term(kernel, term_env, scope, proposition)?;
            let expansion = macros::exfalso(kernel, falsity, proposition)
                .map_err(|err| format!("exfalso: {err}"))?;
            Ok(expansion_steps(expansion))
        }
        Call::Deduct2 { thm, first, second } => {
            let theorem = lookup_thm(thm_env, thm)?;
            let first = intern_term(kernel, term_env, scope, first)?;
            let second = intern_term(kernel, term_env, scope, second)?;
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
            let hypothesis = intern_term(kernel, term_env, scope, hypothesis)?;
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
                let id = term_text::intern_scoped(kernel, term_env, scope, expr)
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
    scope: &mut AtomScope,
    expr: &TermExpr,
) -> Result<TermId, String> {
    term_text::intern_scoped(kernel, term_env, scope, expr)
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
        "ax_mul_0" => kernel.ax_mul_0(terms[0]),
        "ax_mul_succ" => kernel.ax_mul_succ(terms[0], terms[1]),
        "ax_natp_mul" => kernel.ax_natp_mul(terms[0], terms[1]),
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
        "ax_and_intro" => kernel.ax_and_intro(terms[0], terms[1]),
        "ax_and_left" => kernel.ax_and_left(terms[0], terms[1]),
        "ax_and_right" => kernel.ax_and_right(terms[0], terms[1]),
        "ax_or_intro_left" => kernel.ax_or_intro_left(terms[0], terms[1]),
        "ax_or_intro_right" => kernel.ax_or_intro_right(terms[0], terms[1]),
        "ax_or_elim" => kernel.ax_or_elim(terms[0], terms[1], terms[2]),
        "ax_lem" => kernel.ax_lem(terms[0]),
        "ax_nat_ind" => kernel.ax_nat_ind(terms[0]),
        "ax_forall_inst" => kernel.ax_forall_inst(terms[0], terms[1]),
        "ax_ex_intro" => kernel.ax_ex_intro(terms[0], terms[1]),
        "ax_iff_intro" => kernel.ax_iff_intro(terms[0], terms[1]),
        "ax_imp_1" => kernel.ax_imp_1(terms[0], terms[1]),
        _ => return Err(format!("unknown rule `{rule}`")),
    };
    result.map_err(|err| format!("{rule}: {err}"))
}
