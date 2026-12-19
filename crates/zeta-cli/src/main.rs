//! `zetaprover` command line interface.
//!
//! The CLI is untrusted: it parses a script, replays it through the kernel and
//! prints the result.  A bug here can only produce a wrong report, not a wrong
//! theorem.

#![forbid(unsafe_code)]

use std::collections::HashMap;
use std::fs;
use std::io::{self, Read};
use std::path::Path;
use std::process;

use zeta_core::{Kernel, Theory};
use zeta_syntax::rules::{is_classical_axiom, rule_allowed_in, AXIOMS, INFERENCE_RULES, MACROS};
use zeta_syntax::{execute_with_base, parse_script, pretty, Session};

const USAGE: &str = "\
ZetaProver — a flat, point-free theorem prover for AI

USAGE:
    zetaprover check <FILE> [--verbose] [--json] [--gvn] [--gvn-report]
    zetaprover batch [--gvn] [--dump] <FILE>...
    zetaprover inline <FILE> [--output <FILE>]
    zetaprover rules [--theory pa|zf|zfc]
    zetaprover --help
    zetaprover --version

ARGUMENTS:
    <FILE>    proof script, or `-` to read from stdin

OPTIONS:
    -v, --verbose    print every checked step
        --json       machine-readable output (success and failure)
        --gvn        enable global value numbering (reuse checked derivations)
        --gvn-report with --gvn, list the values that were derived most often
    -o, --output     write the inlined proof to this file (default: stdout)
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
            let mut theory = Theory::Pa;
            let mut index = 1;
            while index < args.len() {
                let arg = args[index].as_str();
                let value = if arg == "--theory" {
                    let Some(value) = args.get(index + 1) else {
                        eprintln!("error: `--theory` requires pa, zf, or zfc");
                        return 2;
                    };
                    index += 2;
                    value.as_str()
                } else if let Some(value) = arg.strip_prefix("--theory=") {
                    index += 1;
                    value
                } else if arg == "-h" || arg == "--help" {
                    print!("{USAGE}");
                    return 0;
                } else {
                    eprintln!("error: unknown option `{arg}`");
                    return 2;
                };
                theory = match value {
                    "pa" => Theory::Pa,
                    "zf" => Theory::Zf,
                    "zfc" => Theory::Zfc,
                    other => {
                        eprintln!("error: unknown theory `{other}`; expected pa, zf, or zfc");
                        return 2;
                    }
                };
            }
            print_rules(theory);
            0
        }
        "batch" => {
            let mut gvn = false;
            let mut dump = false;
            let mut files: Vec<&str> = Vec::new();
            for arg in &args[1..] {
                match arg.as_str() {
                    "--gvn" => gvn = true,
                    "--dump" => dump = true,
                    other if other.starts_with('-') && other != "-" => {
                        eprintln!("error: unknown option `{other}`");
                        return 2;
                    }
                    other => files.push(other),
                }
            }
            batch(&files, gvn, dump)
        }
        "check" => {
            let mut file: Option<&str> = None;
            let mut verbose = false;
            let mut json = false;
            let mut gvn = false;
            let mut gvn_report = false;
            for arg in &args[1..] {
                match arg.as_str() {
                    "-v" | "--verbose" => verbose = true,
                    "--json" => json = true,
                    "--gvn" => gvn = true,
                    "--gvn-report" => gvn_report = true,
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

            check(file, verbose, json, gvn, gvn_report)
        }
        "inline" => {
            let mut file: Option<&str> = None;
            let mut output: Option<&str> = None;
            let mut index = 1;
            while index < args.len() {
                let arg = args[index].as_str();
                if arg == "-o" || arg == "--output" {
                    let Some(value) = args.get(index + 1) else {
                        eprintln!("error: `{arg}` requires an output file");
                        return 2;
                    };
                    output = Some(value.as_str());
                    index += 2;
                } else if let Some(value) = arg.strip_prefix("--output=") {
                    output = Some(value);
                    index += 1;
                } else if arg == "-h" || arg == "--help" {
                    print!("{USAGE}");
                    return 0;
                } else if arg.starts_with('-') && arg != "-" {
                    eprintln!("error: unknown option `{arg}`");
                    return 2;
                } else {
                    if file.is_some() {
                        eprintln!("error: expected exactly one proof file");
                        return 2;
                    }
                    file = Some(arg);
                    index += 1;
                }
            }
            let Some(file) = file else {
                eprintln!("error: `inline` requires a proof file\n");
                eprint!("{USAGE}");
                return 2;
            };
            let source = match read_source(file) {
                Ok(source) => source,
                Err(err) => {
                    eprintln!("error: cannot read `{file}`: {err}");
                    return 2;
                }
            };
            let base = if file == "-" {
                Path::new(".")
            } else {
                Path::new(file).parent().unwrap_or_else(|| Path::new("."))
            };
            let inlined = match zeta_syntax::inline_with_base(&source, base) {
                Ok(text) => text,
                Err(err) => {
                    eprintln!("error: {file}: {err}");
                    return 1;
                }
            };
            match output {
                Some(path) => {
                    if let Err(err) = fs::write(path, inlined) {
                        eprintln!("error: cannot write `{path}`: {err}");
                        return 2;
                    }
                }
                None => print!("{inlined}"),
            }
            0
        }
        other => {
            eprintln!("error: unknown command `{other}`\n");
            eprint!("{USAGE}");
            2
        }
    }
}

/// Checks many scripts in one long-lived session and reports the amortization.
fn batch(files: &[&str], gvn: bool, dump: bool) -> i32 {
    let started = std::time::Instant::now();
    // Each theory gets its own session: a kernel owns one arena and one import
    // cache, so `TermId` and `Thm` values must never cross between pools.
    let mut pools: HashMap<Theory, Session> = HashMap::new();
    let mut steps = 0usize;
    let mut failed = 0;
    for file in files {
        let source = match read_source(file) {
            Ok(source) => source,
            Err(err) => {
                eprintln!("error: cannot read `{file}`: {err}");
                failed += 1;
                continue;
            }
        };
        let script = match parse_script(&source) {
            Ok(script) => script,
            Err(err) => {
                eprintln!("error: {file}: {err}");
                failed += 1;
                continue;
            }
        };
        let theory = script.theory;
        let session = pools.entry(theory).or_insert_with(|| {
            if gvn {
                Session::with_theory_gvn(theory)
            } else {
                Session::with_theory(theory)
            }
        });
        let base = Path::new(file).parent().unwrap_or_else(|| Path::new("."));
        match session.check(&script, base) {
            Ok(execution) => {
                steps += execution.steps.len();
                if dump {
                    println!(
                        "{file}\t{}\t{}",
                        execution.steps.len(),
                        session.kernel().rpn(execution.conclusion.prop())
                    );
                }
            }
            Err(err) => {
                eprintln!("error: {file}: {err}");
                failed += 1;
            }
        }
    }
    let elapsed = started.elapsed();
    let cached_imports: usize = pools.values().map(Session::cached_imports).sum();
    println!(
        "batch: {} scripts, {steps} steps, {} cached imports, {:.2?}{}",
        files.len(),
        cached_imports,
        elapsed,
        if failed > 0 {
            format!(", {failed} failed")
        } else {
            String::new()
        }
    );
    if gvn {
        let mut stats = zeta_core::GvnStats::default();
        for session in pools.values() {
            if let Some(pool) = session.kernel().gvn_stats() {
                stats.lookups += pool.lookups;
                stats.hits += pool.hits;
                stats.inserted += pool.inserted;
                stats.distinct += pool.distinct;
                stats.gate_lookups += pool.gate_lookups;
                stats.gate_hits += pool.gate_hits;
                stats.sort_hits += pool.sort_hits;
                stats.sort_misses += pool.sort_misses;
            }
        }
        println!(
            "  gvn: {} of {} derivations reused ({:.1}%), sort {} of {} memoized ({:.1}%)",
            stats.hits,
            stats.lookups,
            stats.hit_rate() * 100.0,
            stats.sort_hits,
            stats.sort_hits + stats.sort_misses,
            stats.sort_hit_rate() * 100.0
        );
    }
    if failed > 0 {
        1
    } else {
        0
    }
}

fn check(file: &str, verbose: bool, json: bool, gvn: bool, gvn_report: bool) -> i32 {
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
    let mut kernel = Kernel::with_theory(script.theory);
    if gvn {
        kernel.enable_gvn();
    }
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
    if gvn_report {
        print_gvn_report(&kernel, &execution);
    }
    if let Some(stats) = kernel.gvn_stats() {
        let values = value_numbering(&execution.steps).0;
        println!(
            "  gvn: {} of {} derivations reused ({:.1}%), gate {} of {} memoized ({:.1}%), sort {} of {} memoized ({:.1}%), {} distinct values for {} steps",
            stats.hits,
            stats.lookups,
            stats.hit_rate() * 100.0,
            stats.gate_hits,
            stats.gate_lookups,
            stats.gate_hit_rate() * 100.0,
            stats.sort_hits,
            stats.sort_hits + stats.sort_misses,
            stats.sort_hit_rate() * 100.0,
            values,
            execution.steps.len()
        );
    }
    if kernel.theory() != Theory::Pa {
        println!(
            "  theory: {} ({})",
            kernel.theory().name(),
            stage_summary(kernel.theory())
        );
    }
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

/// Human-readable status of the theory implementation stage.
fn stage_summary(theory: Theory) -> &'static str {
    match theory {
        Theory::Pa => "PA arithmetic theory",
        Theory::Zf => "implemented through Z4: ZF axioms complete (extensionality, empty set, pairing, separation, replacement, union, power set, infinity and foundation); choice unavailable in ZF",
        Theory::Zfc => {
            "implemented through Z4: all ZF axioms plus choice (ZFC axiom list complete; ZFC may import ZF proofs)"
        }
    }
}

fn print_rules(theory: Theory) {
    let set_mode = theory != Theory::Pa;
    println!(
        "ZetaProver {} — kernel rule vocabulary\n",
        env!("CARGO_PKG_VERSION")
    );
    if set_mode {
        println!("Theory: {} ({})\n", theory.name(), stage_summary(theory));
    }

    println!("Inference rules (derivations; `assume` opens, `deduct` discharges):");
    for rule in INFERENCE_RULES
        .iter()
        .filter(|rule| rule_allowed_in(rule.name, theory))
    {
        println!("  {:<34} {}", rule.signature, rule.summary);
    }

    println!("\nAxiom schemas (all arguments are terms):");
    for axiom in AXIOMS
        .iter()
        .filter(|axiom| rule_allowed_in(axiom.name, theory))
    {
        let marker = if is_classical_axiom(axiom.name) {
            "  [classical]"
        } else {
            ""
        };
        println!("  {:<34} {}{marker}", axiom.signature, axiom.summary);
    }
    if set_mode {
        println!(
            "\nAxioms marked [classical] are available by default in {} scripts;\nclassical use is still recorded in the axiom dependency list.",
            theory.name().to_uppercase()
        );
    } else {
        println!(
            "\nAxioms marked [classical] are only usable in a script that declares\n`classical` at the top; importing a proof that uses them requires the same."
        );
    }

    println!("\nSort discipline (checked at the kernel boundary, no AST tags):");
    if set_mode {
        println!("  {:<34}", "False : Prop");
        println!("  {:<34}", "= : A -> A -> Prop");
        println!("  {:<34}", "→ : Prop -> Prop -> Prop");
        println!("  {:<34}", "∀ : (Set -> Prop) -> Prop");
        println!("  {:<34}", "∃ : (Set -> Prop) -> Prop");
        println!("  {:<34}", "∈ : Set -> Set -> Prop");
        println!("  {:<34}", "∨ : Prop -> Prop -> Prop");
        println!("  {:<34} usual combinator signatures", "I, K, B, C, S");
        println!("  every other atom is a parameter with one persistent sort");
        println!("  ill-sorted instances are rejected");
    } else {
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
    }

    println!("\nDerived-rule macros (untrusted; they expand to primitive calls):");
    for mac in MACROS
        .iter()
        .filter(|mac| rule_allowed_in(mac.name, theory))
    {
        // Φ is PA-only: in set theories bracket abstraction falls back to
        // I/K/B/C/S, so the normal form never contains Φ there.
        let summary = if set_mode {
            mac.summary.replace("I/K/B/C/S/Φ", "I/K/B/C/S")
        } else {
            mac.summary.to_owned()
        };
        let expansion = if set_mode {
            mac.expansion.replace("I/K/B/C/S/Φ", "I/K/B/C/S")
        } else {
            mac.expansion.to_owned()
        };
        println!("  {:<46} {}", mac.signature, summary);
        println!("  {:<46} expands to: {}", "", expansion);
    }

    if set_mode {
        println!("\nProof scripts are flat and SSA-style:");
        println!("  theory zf");
        println!("  term P_y = λy. (y x =)");
        println!("  refl = ax_eq_refl(x)");
        println!("  py = fold_pred(@refl, $P_y, x)");
        println!("  intro = ax_ex_intro($P_y, x)");
        println!("  exists = mp(@py, @intro)");
        println!("  goal = generalize(x, @exists)");
        println!();
        println!("Hilbert deduction stays flat: each step carries its own hypothesis set.");
        println!("  h = assume((x a ∈))                 # ⊢ x ∈ a          [open: x ∈ a]");
        println!("  step = deduct(@h, (x a ∈))          # ⊢ x ∈ a → x ∈ a");
        println!("The final derivation must be closed (Γ = ∅).");
        println!();
        println!("Lambdas are bracket-abstracted into I/K/B/C/S; predicate folds are proof-producing macros.");
        println!("  term p = λx. (x a ∈)                # x ∈ a predicate");
        println!("  h = assume((x $p))");
        println!("  u = unfold_pred(@h, $p, x)");
    } else {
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

/// Prints the values that the trace derived more than once, most repeated first.
///
/// Each entry is one *value*: the same proposition under the same hypothesis
/// set.  A block of identical steps is the raw material for the roadmap's
/// "factor repeated sub-derivations into a lemma" compression step.
fn print_gvn_report(kernel: &Kernel, execution: &zeta_syntax::Execution) {
    let (distinct, numbers) = value_numbering(&execution.steps);
    let mut counts: HashMap<u32, (usize, usize)> = HashMap::new();
    for (index, vn) in numbers.iter().enumerate() {
        let entry = counts.entry(*vn).or_insert((0, index));
        entry.0 += 1;
    }
    let mut repeated: Vec<(u32, usize, usize)> = counts
        .into_iter()
        .filter(|(_, (count, _))| *count > 1)
        .map(|(vn, (count, first))| (vn, count, first))
        .collect();
    repeated.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));

    println!();
    println!(
        "  GVN: {} steps, {distinct} distinct values, {} repeated",
        execution.steps.len(),
        execution.steps.len().saturating_sub(distinct)
    );
    if repeated.is_empty() {
        println!("  no value is derived twice");
        return;
    }
    println!("  most repeated values (first occurrence, count, rule):");
    for (_vn, count, first) in repeated.iter().take(10) {
        println!(
            "    x{count:<4} #{:<5} {:<12} {}",
            first + 1,
            execution.steps[*first].rule,
            pretty(kernel, execution.steps[*first].prop)
        );
    }
}

/// Dense value numbers for a trace: two steps get the same id exactly when they
/// derived the same theorem, i.e. the same `(proposition, hypothesis set)`.  The
/// kernel interns both, so the pair is a canonical value number.
fn value_numbering(steps: &[zeta_syntax::ExecutedStep]) -> (usize, Vec<u32>) {
    use std::collections::HashMap;

    let mut ids: HashMap<(u32, Vec<u32>), u32> = HashMap::new();
    let mut numbers = Vec::with_capacity(steps.len());
    for step in steps {
        let key = (
            step.prop.index() as u32,
            step.hypotheses
                .iter()
                .map(|hyp| hyp.index() as u32)
                .collect::<Vec<_>>(),
        );
        let next = ids.len() as u32;
        numbers.push(*ids.entry(key).or_insert(next));
    }
    (ids.len(), numbers)
}

fn emit_json_success(file: &str, kernel: &Kernel, execution: &zeta_syntax::Execution) {
    let (distinct_values, numbers) = value_numbering(&execution.steps);
    println!("{{");
    println!("  \"ok\": true,");
    println!("  \"file\": \"{}\",", json_escape(file));
    if kernel.theory() != Theory::Pa {
        println!("  \"theory\": \"{}\",", kernel.theory().name());
        println!("  \"stage\": \"Z4\",");
        println!(
            "  \"stage_note\": \"{}\",",
            json_escape(stage_summary(kernel.theory()))
        );
        let mut axioms = execution.used_axioms.clone();
        axioms.sort();
        axioms.dedup();
        let used = axioms
            .iter()
            .map(|axiom| format!("\"{}\"", json_escape(axiom)))
            .collect::<Vec<_>>()
            .join(", ");
        println!("  \"used_axioms\": [{}],", used);
    }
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
            "    {{\"index\": {}, \"vn\": {}, \"name\": \"{}\", \"rule\": \"{}\", \"line\": {}, \"prop\": \"{}\", \"pretty\": \"{}\", \"hypotheses\": [{}]}}{}",
            index + 1,
            numbers[index],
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
    match kernel.gvn_stats() {
        Some(stats) => println!(
            "  \"gvn\": {{\"enabled\": true, \"lookups\": {}, \"hits\": {}, \"hit_rate\": {:.6}, \"gate_lookups\": {}, \"gate_hits\": {}, \"gate_hit_rate\": {:.6}, \"distinct_values\": {}, \"steps\": {}, \"redundant_steps\": {}}},",
            stats.lookups,
            stats.hits,
            stats.hit_rate(),
            stats.gate_lookups,
            stats.gate_hits,
            stats.gate_hit_rate(),
            distinct_values,
            execution.steps.len(),
            execution.steps.len().saturating_sub(distinct_values)
        ),
        None => println!(
            "  \"gvn\": {{\"enabled\": false, \"distinct_values\": {}, \"steps\": {}, \"redundant_steps\": {}}},",
            distinct_values,
            execution.steps.len(),
            execution.steps.len().saturating_sub(distinct_values)
        ),
    }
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
