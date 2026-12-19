//! Parses proof scripts into the typed script AST.

use std::collections::HashSet;

use zeta_core::Theory;

use crate::script_ast::{Check, ImportBinding, ImportDef, Script, Step, TermDef};
use crate::script_call::{
    is_identifier, matching_paren, parse_call, parse_term_at, split_args, ParseError,
};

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
        // `theory` is only a declaration when it is the first word and is not
        // the left-hand side of a step assignment (`theory = ...`).  This
        // keeps the original PA grammar in which `theory` is an ordinary
        // identifier.
        if first == "theory" && !rest.starts_with('=') {
            if seen_statement {
                return Err(ParseError {
                    line: line_no,
                    message: "`theory` declaration must appear before other statements".to_owned(),
                });
            }
            if script.theory_line.is_some() {
                return Err(ParseError {
                    line: line_no,
                    message: "duplicate `theory` declaration".to_owned(),
                });
            }
            let mut parts = rest.split_whitespace();
            let Some(name) = parts.next() else {
                return Err(ParseError {
                    line: line_no,
                    message: "`theory` requires `pa`, `zf`, or `zfc`".to_owned(),
                });
            };
            if parts.next().is_some() {
                return Err(ParseError {
                    line: line_no,
                    message: "`theory` takes exactly one argument: `pa`, `zf`, or `zfc`".to_owned(),
                });
            }
            let theory = match name {
                "pa" => Theory::Pa,
                "zf" => Theory::Zf,
                "zfc" => Theory::Zfc,
                other => {
                    return Err(ParseError {
                        line: line_no,
                        message: format!(
                            "unknown theory `{other}`; expected lowercase `pa`, `zf`, or `zfc`"
                        ),
                    });
                }
            };
            script.theory = theory;
            script.theory_line = Some(line_no);
            continue;
        }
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
            "term" | "private" if first == "term" || split_first_word(rest).0 == "term" => {
                let private = first == "private";
                let mut def = parse_term_def(
                    if private {
                        split_first_word(rest).1
                    } else {
                        rest
                    },
                    line_no,
                )?;
                def.private = private;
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
        private: false,
        name: name.to_owned(),
        expr,
        line,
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
