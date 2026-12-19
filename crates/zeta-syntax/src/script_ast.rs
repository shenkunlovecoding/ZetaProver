//! Parsed proof-script model shared by the parser and executor.

use zeta_core::Theory;

use crate::term_text::TermExpr;

/// One explicit step of a left-to-right theorem specialization.
#[derive(Debug, Clone)]
pub enum SpecializeArg {
    Term(TermExpr),
    Proof(String),
}

/// A checked theorem-script import (`import NAME = "path.zp"`).
///
/// Importing replays the file in the caller's kernel, exposes every named step
/// as `@NAME::step`, and additionally binds `NAME` itself to the file's final
/// (closed) theorem. Optional `(param := term)` bindings instantiate the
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
    /// Local alias only; never exported under an import namespace.
    pub private: bool,
    /// Definition name, referenced as `$name`.
    pub name: String,
    /// Parsed right-hand side.
    pub expr: TermExpr,
    /// One-based source line.
    pub line: usize,
}

/// One rule application in the parsed script.
#[derive(Debug, Clone)]
pub enum Call {
    /// `specialize(@thm, x, @hx, ...)`
    Specialize {
        thm: String,
        args: Vec<SpecializeArg>,
    },
    /// `witness(@exists, x)`
    Witness { exists: String, param: TermExpr },
    /// `finish_witness(@exists, x, @body)`
    FinishWitness {
        exists: String,
        param: TermExpr,
        body: String,
    },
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
            Call::Specialize { .. } => "specialize",
            Call::Witness { .. } => "witness",
            Call::FinishWitness { .. } => "finish_witness",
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
    /// Theory declared by the top-of-file `theory pa|zf|zfc` declaration.
    ///
    /// Missing declarations default to PA, preserving the original script
    /// grammar.
    pub theory: Theory,
    /// One-based source line of the explicit `theory` declaration, if any.
    pub theory_line: Option<usize>,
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

impl Script {
    /// Stable merge of the two declaration streams. Keep the old terms-first
    /// order until a qualified reference needs an import. Never reorder local
    /// aliases (forward references and recursive definitions stay invalid).
    pub(crate) fn declarations(&self) -> Vec<Declaration<'_>> {
        fn visit(
            expr: &TermExpr,
            imports: &std::collections::HashMap<&str, usize>,
            end: &mut usize,
        ) {
            match expr {
                TermExpr::Ref(name) => {
                    if let Some((ns, _)) = name.split_once("::") {
                        if let Some(index) = imports.get(ns) {
                            *end = (*end).max(*index + 1);
                        }
                    }
                }
                TermExpr::List(items) => items.iter().for_each(|item| visit(item, imports, end)),
                TermExpr::Lambda { body, .. } => visit(body, imports, end),
                TermExpr::Atom(_) => {}
            }
        }
        let indices = self
            .imports
            .iter()
            .enumerate()
            .map(|(i, imp)| (imp.name.as_str(), i))
            .collect();
        let mut declarations = Vec::with_capacity(self.terms.len() + self.imports.len());
        let mut next = 0;
        for def in &self.terms {
            let mut end = next;
            visit(&def.expr, &indices, &mut end);
            declarations.extend((next..end).map(Declaration::Import));
            declarations.push(Declaration::Term(def));
            next = end;
        }
        declarations.extend((next..self.imports.len()).map(Declaration::Import));
        declarations
    }
}

pub(crate) enum Declaration<'a> {
    Import(usize),
    Term(&'a TermDef),
}
