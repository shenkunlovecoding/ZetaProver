//! Parses one proof-script rule call into its typed AST representation.

use std::fmt;

use crate::rules::{axiom_arity, is_known_rule, rule_arity};
use crate::script_ast::{Call, SpecializeArg};
use crate::term_text::{self, TermExpr};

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

pub(super) fn parse_term_at(
    source: &str,
    line: usize,
    context: &str,
) -> Result<TermExpr, ParseError> {
    term_text::parse_term(source).map_err(|err| ParseError {
        line,
        message: format!("{context}: {err}"),
    })
}

pub(super) fn parse_call(source: &str, line: usize) -> Result<Call, ParseError> {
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

pub(super) fn matching_paren(source: &str) -> Option<usize> {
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

pub(super) fn split_args(inner: &str, line: usize) -> Result<Vec<&str>, ParseError> {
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
    let arity = rule_arity(rule).expect("known rule has an arity");
    match rule {
        "specialize" => {
            if args.len() < arity {
                return Err(ParseError {
                    line,
                    message: format!(
                        "`specialize` expects {arity} arguments or more, got {}",
                        args.len()
                    ),
                });
            }
            Ok(Call::Specialize {
                thm: step_reference(args[0], line)?,
                args: args[1..]
                    .iter()
                    .map(|arg| {
                        if arg.starts_with('@') {
                            step_reference(arg, line).map(SpecializeArg::Proof)
                        } else {
                            parse_term_at(arg, line, "argument of `specialize`")
                                .map(SpecializeArg::Term)
                        }
                    })
                    .collect::<Result<_, _>>()?,
            })
        }
        "witness" | "finish_witness" => {
            require_arity(rule, args, arity, line)?;
            let exists = step_reference(args[0], line)?;
            let param = parse_term_at(args[1], line, "witness eigenparameter")?;
            if rule == "witness" {
                Ok(Call::Witness { exists, param })
            } else {
                Ok(Call::FinishWitness {
                    exists,
                    param,
                    body: step_reference(args[2], line)?,
                })
            }
        }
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

fn step_reference(source: &str, line: usize) -> Result<String, ParseError> {
    let source = source.trim();
    let Some(name) = source.strip_prefix('@') else {
        return Err(ParseError {
            line,
            message: format!("expected a step reference `@name`, got `{source}`"),
        });
    };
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

pub(super) fn is_identifier(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
}

fn is_qualified_name(name: &str) -> bool {
    !name.is_empty() && name.split("::").all(is_identifier)
}
