//! `zetaprover` command line interface.
//!
//! The CLI is untrusted: it parses a script, replays it through the kernel and
//! prints the result.  A bug here can only produce a wrong report, not a wrong
//! theorem.

#![forbid(unsafe_code)]

use std::fs;
use std::io::{self, Read};
use std::path::Path;
use std::process;

use zeta_core::Kernel;
use zeta_syntax::rules::{is_classical_axiom, AXIOMS, INFERENCE_RULES, MACROS};
use zeta_syntax::{execute_with_base, parse_script, pretty};

const USAGE: &str = "\
ZetaProver — a flat, point-free theorem prover for AI

USAGE:
    zetaprover check <FILE> [--verbose] [--json]
    zetaprover rules
    zetaprover --help
    zetaprover --version

ARGUMENTS:
    <FILE>    proof script, or `-` to read from stdin

OPTIONS:
    -v, --verbose    print every checked step
        --json       machine-readable output (success and failure)
    -h, --help       show this help
    -V, --version    show the version
";

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    process::exit(run(&args));
}

fn run(args: &[String]) -> i32 {
    let Some(command) = args.first().map(String::as_str) else {
        print!("{USAGE}");
        return 0;
    };

    match command {
        "-h" | "--help" | "help" => {
            print!("{USAGE}");
            0
        }
        "-V" | "--version" | "version" => {
            println!("zetaprover {}", env!("CARGO_PKG_VERSION"));
            0
        }
        "rules" => {
            print_rules();
            0
        }
        "check" => {
            let mut file: Option<&str> = None;
            let mut verbose = false;
            let mut json = false;
            for arg in &args[1..] {
                match arg.as_str() {
                    "-v" | "--verbose" => verbose = true,
                    "--json" => json = true,
                    "-h" | "--help" => {
                        print!("{USAGE}");
                        return 0;
                    }
                    other if other.starts_with('-') && other != "-" => {
                        eprintln!("error: unknown option `{other}`\n");
                        eprint!("{USAGE}");
                        return 2;
                    }
                    other => {
                        if file.is_some() {
                            eprintln!("error: expected exactly one proof file");
                            return 2;
                        }
                        file = Some(other);
                    }
                }
            }

            let Some(file) = file else {
                eprintln!("error: `check` requires a proof file\n");
                eprint!("{USAGE}");
                return 2;
            };

            check(file, verbose, json)
        }
        other => {
            eprintln!("error: unknown command `{other}`\n");
            eprint!("{USAGE}");
            2
        }
    }
}

fn check(file: &str, verbose: bool, json: bool) -> i32 {
    let source = match read_source(file) {
        Ok(source) => source,
        Err(err) => {
            if json {
                emit_json_io_error(file, &err.to_string());
            } else {
                eprintln!("error: cannot read `{file}`: {err}");
            }
            return 2;
        }
    };

    let script = match parse_script(&source) {
        Ok(script) => script,
        Err(err) => {
            if json {
                emit_json_parse_error(file, err.line, &err.message);
            } else {
                eprintln!("error: {file}: {err}");
            }
            return 1;
        }
    };

    let started = std::time::Instant::now();
    let mut kernel = Kernel::new();
    let base = Path::new(file).parent().unwrap_or_else(|| Path::new("."));
    let execution = match execute_with_base(&script, &mut kernel, base) {
        Ok(execution) => execution,
        Err(err) => {
            if json {
                emit_json_exec_error(
                    file,
                    err.line,
                    err.step.as_deref(),
                    &err.message,
                    err.completed,
                );
            } else {
                eprintln!("error: {file}: {err}");
                if err.completed > 0 {
                    eprintln!(
                        "  ({} step{} checked successfully before the failure)",
                        err.completed,
                        if err.completed == 1 { "" } else { "s" }
                    );
                }
            }
            return 1;
        }
    };
    let elapsed = started.elapsed();

    let conclusion = execution.conclusion.prop();
    if json {
        emit_json_success(file, &kernel, &execution);
        return 0;
    }

    if verbose {
        println!("  {:>4}  {:<20} {:<22} ⊢", "#", "step", "rule");
        for (index, step) in execution.steps.iter().enumerate() {
            let open = if step.hypotheses.is_empty() {
                String::new()
            } else {
                format!(
                    "   [open: {}]",
                    step.hypotheses
                        .iter()
                        .map(|hyp| kernel.rpn(*hyp))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            };
            println!(
                "  {:>4}  {:<20} {:<22} {}{}",
                index + 1,
                step.name,
                step.rule,
                pretty(&kernel, step.prop),
                open
            );
        }
        println!();
    }

    println!(
        "✓ {file}: {} step{} in {:.2?}",
        execution.steps.len(),
        if execution.steps.len() == 1 { "" } else { "s" },
        elapsed
    );
    println!("  ⊢ {}", pretty(&kernel, conclusion));
    println!("  rpn: {}", kernel.rpn(conclusion));
    0
}

fn read_source(file: &str) -> io::Result<String> {
    if file == "-" {
        let mut source = String::new();
        io::stdin().read_to_string(&mut source)?;
        Ok(source)
    } else {
        fs::read_to_string(file)
    }
}

fn print_rules() {
    println!(
        "ZetaProver {} — kernel rule vocabulary\n",
        env!("CARGO_PKG_VERSION")
    );

    println!("Inference rules (derivations; `assume` opens, `deduct` discharges):");
    for rule in INFERENCE_RULES {
        println!("  {:<34} {}", rule.signature, rule.summary);
    }

    println!("\nAxiom schemas (all arguments are terms):");
    for axiom in AXIOMS {
        let marker = if is_classical_axiom(axiom.name) {
            "  [classical]"
        } else {
            ""
        };
        println!("  {:<34} {}{marker}", axiom.signature, axiom.summary);
    }
    println!(
        "\nAxioms marked [classical] are only usable in a script that declares\n`classical` at the top; importing a proof that uses them requires the same."
    );

    println!("\nSort discipline (checked at the kernel boundary, no AST tags):");
    println!("  {:<34}", "False : Prop");
    println!("  {:<34}", "0 : Nat, succ : Nat -> Nat");
    println!("  {:<34}", "+ : Nat -> Nat -> Nat");
    println!("  {:<34}", "* : Nat -> Nat -> Nat");
    println!("  {:<34}", "natp : Nat -> Prop");
    println!("  {:<34}", "= : A -> A -> Prop");
    println!("  {:<34}", "→ : Prop -> Prop -> Prop");
    println!("  {:<34}", "∀ : (Nat -> Prop) -> Prop");
    println!("  {:<34}", "∃ : (Nat -> Prop) -> Prop");
    println!("  {:<34}", "≤ : Nat -> Nat -> Prop");
    println!("  {:<34}", "< : Nat -> Nat -> Prop");
    println!("  {:<34}", "- : Nat -> Nat -> Nat (truncated subtraction)");
    println!("  {:<34}", "∨ : Prop -> Prop -> Prop");
    println!("  {:<34} usual combinator signatures", "I, K, B, C, S, Φ");
    println!("  every other atom is a parameter with one persistent sort");
    println!("  ill-sorted instances (e.g. `natp (natp 0)`) are rejected");

    println!("\nDerived-rule macros (untrusted; they expand to primitive calls):");
    for mac in MACROS {
        println!("  {:<46} {}", mac.signature, mac.summary);
        println!("  {:<46} expands to: {}", "", mac.expansion);
    }

    println!("\nProof scripts are flat and SSA-style:");
    println!("  term G = (+ 0 C)");
    println!("  plus0 = ax_plus_0()");
    println!("  px = instantiate_mp(@plus0, $P, x)");
    println!("  goal = forall_intro($P, x, @px)");
    println!("  check ((→ natp (= (+ 0 C) I Φ) Φ) ∀)");
    println!();
    println!("Hilbert deduction stays flat: each step carries its own hypothesis set.");
    println!("  h = assume($natp_x)                 # ⊢ natp x        [open: natp x]");
    println!("  step = deduct(@proof, $natp_x)      # ⊢ natp x → P");
    println!("  goal = nat_ind($p, @base, @step)    # macro: ax_nat_ind + mp + mp");
    println!("The final derivation must be closed (Γ = ∅).");
    println!();
    println!("Lambdas are bracket-abstracted; predicate folds are proof-producing macros.");
    println!("  term p = λn. ((0 n +) n =)          # ⟹ (= (0 +) I Φ)");
    println!("  eq00 = ...                          # ⊢ 0 + 0 = 0");
    println!("  base = fold_pred(@eq00, $p, 0)      # ⊢ p 0");
    println!("  h = assume((x $p))");
    println!("  u = unfold_pred(@h, $p, x)          # ⊢ 0 + x = x");
}

// ---------------------------------------------------------------------------
// JSON output (hand-written; no external dependencies)
// ---------------------------------------------------------------------------

fn json_escape(source: &str) -> String {
    let mut out = String::with_capacity(source.len() + 2);
    for ch in source.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            ch if (ch as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", ch as u32));
            }
            ch => out.push(ch),
        }
    }
    out
}

fn emit_json_success(file: &str, kernel: &Kernel, execution: &zeta_syntax::Execution) {
    println!("{{");
    println!("  \"ok\": true,");
    println!("  \"file\": \"{}\",", json_escape(file));
    println!("  \"step_count\": {},", execution.steps.len());
    println!("  \"steps\": [");
    for (index, step) in execution.steps.iter().enumerate() {
        let comma = if index + 1 == execution.steps.len() {
            ""
        } else {
            ","
        };
        let hypotheses = step
            .hypotheses
            .iter()
            .map(|hyp| format!("\"{}\"", json_escape(&kernel.rpn(*hyp))))
            .collect::<Vec<_>>()
            .join(", ");
        println!(
            "    {{\"index\": {}, \"name\": \"{}\", \"rule\": \"{}\", \"line\": {}, \"prop\": \"{}\", \"pretty\": \"{}\", \"hypotheses\": [{}]}}{}",
            index + 1,
            json_escape(&step.name),
            json_escape(&step.rule),
            step.line,
            json_escape(&kernel.rpn(step.prop)),
            json_escape(&pretty(kernel, step.prop)),
            hypotheses,
            comma
        );
    }
    println!("  ],");
    let conclusion = execution.conclusion.prop();
    println!("  \"conclusion\": {{");
    println!(
        "    \"prop\": \"{}\",",
        json_escape(&kernel.rpn(conclusion))
    );
    println!(
        "    \"pretty\": \"{}\"",
        json_escape(&pretty(kernel, conclusion))
    );
    println!("  }},");
    match &execution.proof_dag {
        Some(dag) => {
            println!("  \"proof_dag\": {{\"version\": 1, \"status\": \"complete\", \"root\": {}, \"nodes\": [", dag.root);
            for (id, node) in dag.nodes.iter().enumerate() {
                let parents = node.parents.iter().map(usize::to_string).collect::<Vec<_>>().join(", ");
                let comma = if id + 1 == dag.nodes.len() { "" } else { "," };
                println!("    {{\"id\": {}, \"name\": \"{}\", \"rule\": \"{}\", \"parents\": [{}], \"closed\": {}}}{}", id, json_escape(&node.name), json_escape(&node.rule), parents, node.closed, comma);
            }
            let mut exports = dag.exports.iter().collect::<Vec<_>>();
            exports.sort_by_key(|(name, _)| *name);
            let export_json = exports.iter().map(|(name, id)| format!("\"{}\": {}", json_escape(name), id)).collect::<Vec<_>>().join(", ");
            println!("  ], \"exports\": {{{}}}}}", export_json);
        }
        None => println!("  \"proof_dag\": {{\"version\": 1, \"status\": \"unavailable\", \"reason\": \"macro expansion or unsupported provenance\"}}"),
    }
    println!("}}");
}

fn emit_json_parse_error(file: &str, line: usize, message: &str) {
    println!("{{");
    println!("  \"ok\": false,");
    println!("  \"file\": \"{}\",", json_escape(file));
    println!("  \"error\": {{");
    println!("    \"kind\": \"parse\",");
    println!("    \"line\": {},", line);
    println!("    \"message\": \"{}\"", json_escape(message));
    println!("  }}");
    println!("}}");
}

fn emit_json_exec_error(
    file: &str,
    line: usize,
    step: Option<&str>,
    message: &str,
    completed: usize,
) {
    println!("{{");
    println!("  \"ok\": false,");
    println!("  \"file\": \"{}\",", json_escape(file));
    println!("  \"error\": {{");
    println!("    \"kind\": \"execute\",");
    println!("    \"line\": {},", line);
    println!("    \"checked_steps\": {},", completed);
    if let Some(step) = step {
        println!("    \"step\": \"{}\",", json_escape(step));
    }
    println!("    \"message\": \"{}\"", json_escape(message));
    println!("  }}");
    println!("}}");
}

fn emit_json_io_error(file: &str, message: &str) {
    println!("{{");
    println!("  \"ok\": false,");
    println!("  \"file\": \"{}\",", json_escape(file));
    println!("  \"error\": {{");
    println!("    \"kind\": \"io\",");
    println!("    \"message\": \"{}\"", json_escape(message));
    println!("  }}");
    println!("}}");
}
