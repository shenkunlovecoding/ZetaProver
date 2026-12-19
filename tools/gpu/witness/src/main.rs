//! Emit untrusted sort derivations for V2. IDs and tables are local to a script.
//! The input is a concatenation of little-endian records from zp-gpu-export.
use std::collections::HashMap;
use std::io::{self, Write};

type Id = u32;
type Result<T> = std::result::Result<T, &'static str>;
const PROP: Id = 0;
const NAT: Id = 1;
const SET: Id = 2;
const NONE: Id = Id::MAX;

#[derive(Clone, Copy)]
enum Ty {
    Base,
    Var,
    Link(Id),
    Arrow(Id, Id),
}

#[derive(Clone, Copy)]
struct Node {
    ty: Ty,
    // A sort reachable from a parameter remains monomorphic in every instance.
    shared: bool,
    stamp: usize,
    copy: Id,
}

#[derive(Default)]
struct Types {
    nodes: Vec<Node>,
    stamp: usize,
}

impl Types {
    fn add(&mut self, ty: Ty, shared: bool) -> Id {
        let id = self.nodes.len() as Id;
        self.nodes.push(Node {
            ty,
            shared,
            stamp: 0,
            copy: NONE,
        });
        id
    }

    fn var(&mut self) -> Id {
        self.add(Ty::Var, false)
    }

    fn arrow(&mut self, a: Id, b: Id) -> Id {
        self.add(
            Ty::Arrow(a, b),
            self.nodes[a as usize].shared && self.nodes[b as usize].shared,
        )
    }

    fn chain(&mut self, args: &[Id], result: Id) -> Id {
        args.iter().rev().fold(result, |r, &a| self.arrow(a, r))
    }

    fn root(&mut self, mut i: Id) -> Id {
        while let Ty::Link(j) = self.nodes[i as usize].ty {
            if let Ty::Link(k) = self.nodes[j as usize].ty {
                self.nodes[i as usize].ty = Ty::Link(k);
            }
            i = j;
        }
        i
    }

    fn occurs(&mut self, key: Id, i: Id, shared: bool) -> Result<()> {
        let i = self.root(i);
        if key == i {
            return Err("infinite sort");
        }
        let n = &mut self.nodes[i as usize];
        if n.stamp == self.stamp || (n.shared && !shared) {
            return Ok(());
        }
        n.stamp = self.stamp;
        n.shared |= shared;
        if let Ty::Arrow(a, b) = n.ty {
            self.occurs(key, a, shared)?;
            self.occurs(key, b, shared)?;
        }
        Ok(())
    }

    fn bind(&mut self, var: Id, i: Id) -> Result<()> {
        self.stamp += 1;
        self.occurs(var, i, self.nodes[var as usize].shared)?;
        self.nodes[var as usize].ty = Ty::Link(i);
        Ok(())
    }

    fn unify(&mut self, a: Id, b: Id) -> Result<()> {
        let a = self.root(a);
        let b = self.root(b);
        if a == b {
            return Ok(());
        }
        match (self.nodes[a as usize].ty, self.nodes[b as usize].ty) {
            (Ty::Var, _) => self.bind(a, b),
            (_, Ty::Var) => self.bind(b, a),
            (Ty::Arrow(x, y), Ty::Arrow(u, v)) => {
                self.unify(x, u)?;
                self.unify(y, v)
            }
            _ => Err("sort mismatch"),
        }
    }

    // Instantiate only the free part of the principal type. Shared children
    // in a type DAG must get the same fresh variable in one occurrence.
    fn instantiate(&mut self, i: Id) -> Id {
        self.stamp += 1;
        self.copy(i)
    }

    fn copy(&mut self, i: Id) -> Id {
        let i = self.root(i);
        let n = self.nodes[i as usize];
        if n.shared {
            return i;
        }
        if n.stamp == self.stamp {
            return n.copy;
        }
        let copy = match n.ty {
            Ty::Var => self.var(),
            Ty::Arrow(a, b) => {
                let x = self.copy(a);
                let y = self.copy(b);
                if x == a && y == b {
                    i
                } else {
                    self.arrow(x, y)
                }
            }
            _ => unreachable!(),
        };
        self.nodes[i as usize].stamp = self.stamp;
        self.nodes[i as usize].copy = copy;
        copy
    }

    // Atom codes follow export/tags.h. Parameters are handled separately.
    fn builtin(&mut self, tag: Id, d: Id) -> Result<Id> {
        if (d == NAT && tag == 22) || (d == SET && matches!(tag,2..=5|10..=12|15|21)) {
            return Err("builtin outside theory");
        }
        Ok(match tag {
            1 => PROP,
            2 => NAT,
            3 => self.arrow(NAT, NAT),
            4 | 5 | 12 => self.chain(&[NAT, NAT], NAT),
            6 => {
                let a = self.var();
                self.chain(&[a, a], PROP)
            }
            7 | 13 | 14 => self.chain(&[PROP, PROP], PROP),
            8 | 9 => {
                let pred = self.arrow(d, PROP);
                self.arrow(pred, PROP)
            }
            10 | 11 => self.chain(&[NAT, NAT], PROP),
            15 => self.arrow(NAT, PROP),
            16 => {
                let a = self.var();
                self.arrow(a, a)
            }
            17 => {
                let a = self.var();
                let b = self.var();
                self.chain(&[a, b], a)
            }
            18..=20 => {
                let (a, b, c) = (self.var(), self.var(), self.var());
                let f = if tag == 18 {
                    self.arrow(b, c)
                } else {
                    self.chain(&[a, b], c)
                };
                let g = if tag == 19 { b } else { self.arrow(a, b) };
                self.chain(&[f, g, a], c)
            }
            21 => {
                let (a, b) = (self.var(), self.var());
                let f = self.chain(&[a, b], PROP);
                let g = self.arrow(NAT, a);
                let h = self.arrow(NAT, b);
                self.chain(&[f, g, h, NAT], PROP)
            }
            22 => self.chain(&[SET, SET], PROP),
            _ => return Err("unknown atom"),
        })
    }
}

#[derive(Clone, Copy)]
struct Scheme {
    term: Id,
    ty: Id,
    // Function and argument scheme IDs and the argument's instantiated sort.
    children: Option<(Id, Id, Id)>,
}

struct Script {
    types: Types,
    domain: Id,
    schemes: Vec<Scheme>,
}

impl Script {
    fn new(theory: Id) -> Result<Self> {
        let mut types = Types::default();
        for _ in 0..3 {
            types.add(Ty::Base, true);
        }
        let domain = match theory {
            0 => NAT,
            1 | 2 => SET,
            _ => return Err("unknown theory"),
        };
        Ok(Self {
            types,
            domain,
            schemes: Vec::new(),
        })
    }

    fn apply(&mut self, term: Id, f: Id, x: Id, force_domain: bool) -> Result<Id> {
        let tf = self.types.instantiate(self.schemes[f as usize].ty);
        let tx = self.types.instantiate(self.schemes[x as usize].ty);
        if force_domain {
            self.types.unify(tx, self.domain)?;
        }
        let ty = self.types.var();
        let arrow = self.types.arrow(tx, ty);
        self.types.unify(tf, arrow)?;
        let id = self.schemes.len() as Id;
        self.schemes.push(Scheme {
            term,
            ty,
            children: Some((f, x, tx)),
        });
        Ok(id)
    }

    fn read_terms(&mut self, terms: &[Id]) -> Result<()> {
        let mut params = HashMap::new();
        for t in terms.chunks_exact(3) {
            let term = self.schemes.len() as Id;
            match t[0] {
                0 => {
                    let ty = if t[1] == 0 {
                        *params
                            .entry(t[2])
                            .or_insert_with(|| self.types.add(Ty::Var, true))
                    } else {
                        self.types.builtin(t[1], self.domain)?
                    };
                    self.schemes.push(Scheme {
                        term,
                        ty,
                        children: None,
                    });
                }
                1 if t[1] < term && t[2] < term => {
                    self.apply(term, t[1], t[2], false)?;
                }
                _ => return Err("invalid term edge"),
            }
        }
        Ok(())
    }

    // Only quantifier-sensitive occurrences constrain the argument sort.
    // Copy the short path to those applications, not their entire subtrees.
    fn specialize(&mut self, id: Id, mask: u8) -> Result<Id> {
        if mask == 0 {
            return Ok(id);
        }
        let s = self.schemes[id as usize];
        let (mut f, mut x, _) = s.children.ok_or("missing domain path")?;
        if mask & 2 != 0 {
            x = self.specialize(x, 1)?;
        }
        if mask & 4 != 0 {
            f = self.specialize(f, 2)?;
        }
        self.apply(s.term, f, x, mask & 1 != 0)
    }

    fn roots(&mut self, steps: &[Id]) -> Result<Vec<Id>> {
        let mut masks = vec![0; steps.len() / 6];
        for (i, s) in steps.chunks_exact(6).enumerate() {
            let (target, mask) = match s[0] {
                6 if s[2] < i as Id => (s[2] as usize, 1), // forall_intro: premise.arg
                7 if s[3] < i as Id => (s[3] as usize, 4), // ex_elim: body.fn.arg.arg
                6 | 7 => return Err("invalid quantifier premise"),
                62 => (i, 2), // ax_forall_inst: prop.arg.arg
                63 => (i, 4), // ax_ex_intro: prop.fn.arg.arg
                _ => continue,
            };
            masks[target] |= mask;
        }
        let nt = self.schemes.len();
        let mut roots = Vec::with_capacity(masks.len());
        for (s, mask) in steps.chunks_exact(6).zip(masks) {
            if s[1] as usize >= nt {
                return Err("invalid proposition");
            }
            let id = self.specialize(s[1], mask)?;
            let ty = self.types.instantiate(self.schemes[id as usize].ty);
            self.types.unify(ty, PROP)?;
            roots.push(id);
        }
        Ok(roots)
    }
}

struct Output {
    types: Vec<[Id; 2]>,
    arrows: HashMap<[Id; 2], Id>,
    witnesses: Vec<[Id; 4]>,
    ids: HashMap<[Id; 4], Id>,
    emitted: HashMap<(Id, Id), Id>,
    roots: Vec<Id>,
}

impl Output {
    fn arrow(&mut self, a: Id, b: Id) -> Id {
        *self.arrows.entry([a, b]).or_insert_with(|| {
            let id = self.types.len() as Id;
            self.types.push([a, b]);
            id
        })
    }

    // During emission, stamp/copy store a short-lived substitution mapping a
    // scheme's type DAG into concrete (canonical, child-first) output types.
    fn match_type(&self, t: &mut Types, i: Id, target: Id) -> Result<()> {
        let i = t.root(i);
        let n = &mut t.nodes[i as usize];
        if n.stamp == t.stamp {
            return if n.copy == target {
                Ok(())
            } else {
                Err("inconsistent specialization")
            };
        }
        n.stamp = t.stamp;
        n.copy = target;
        match n.ty {
            Ty::Arrow(a, b) if target > SET => {
                let [x, y] = self.types[target as usize];
                self.match_type(t, a, x)?;
                self.match_type(t, b, y)
            }
            Ty::Base if i == target => Ok(()),
            Ty::Var if !n.shared || target == PROP => Ok(()),
            _ => Err("sort specialization failed"),
        }
    }

    fn freeze(&mut self, t: &mut Types, i: Id) -> Id {
        let i = t.root(i);
        let n = t.nodes[i as usize];
        if n.stamp == t.stamp {
            return n.copy;
        }
        let id = match n.ty {
            Ty::Arrow(a, b) => {
                let x = self.freeze(t, a);
                let y = self.freeze(t, b);
                self.arrow(x, y)
            }
            Ty::Base => i,
            Ty::Var => PROP, // unconstrained sorts admit a uniform concrete choice
            Ty::Link(_) => unreachable!(),
        };
        t.nodes[i as usize].stamp = t.stamp;
        t.nodes[i as usize].copy = id;
        id
    }

    fn emit(&mut self, script: &mut Script, id: Id, target: Id) -> Result<Id> {
        if let Some(&w) = self.emitted.get(&(id, target)) {
            return Ok(w);
        }
        let s = script.schemes[id as usize];
        script.types.stamp += 1;
        self.match_type(&mut script.types, s.ty, target)?;
        let (f, x) = if let Some((f, x, tx)) = s.children {
            let a = self.freeze(&mut script.types, tx);
            let arrow = self.arrow(a, target);
            (self.emit(script, f, arrow)?, self.emit(script, x, a)?)
        } else {
            (NONE, NONE)
        };
        let row = [s.term, target, f, x];
        let w = *self.ids.entry(row).or_insert_with(|| {
            let n = self.witnesses.len() as Id;
            self.witnesses.push(row);
            n
        });
        self.emitted.insert((id, target), w);
        Ok(w)
    }

    fn build(theory: Id, terms: &[Id], steps: &[Id]) -> Result<Self> {
        let mut script = Script::new(theory)?;
        script.read_terms(terms)?;
        let roots = script.roots(steps)?;
        let mut output = Self {
            types: vec![[0, 0]; 3],
            arrows: HashMap::new(),
            witnesses: Vec::new(),
            ids: HashMap::new(),
            emitted: HashMap::new(),
            roots: Vec::with_capacity(roots.len()),
        };
        for id in roots {
            let root = output.emit(&mut script, id, PROP)?;
            output.roots.push(root);
        }
        Ok(output)
    }

    fn write(self, out: &mut impl Write) -> io::Result<()> {
        let header = [self.types.len() as Id, self.witnesses.len() as Id];
        for word in header
            .into_iter()
            .chain(self.types.into_iter().flatten())
            .chain(self.witnesses.into_iter().flatten())
            .chain(self.roots)
        {
            out.write_all(&word.to_le_bytes())?;
        }
        Ok(())
    }
}

fn main() -> std::result::Result<(), Box<dyn std::error::Error>> {
    let path = std::env::args_os()
        .nth(1)
        .ok_or("usage: zp-gpu-witness V2.bin")?;
    let bytes = std::fs::read(path)?;
    if bytes.is_empty() || bytes.len() % 4 != 0 {
        return Err("invalid input length".into());
    }
    let mut out = io::BufWriter::new(io::stdout().lock());
    let mut input = bytes.as_slice();
    let (mut scripts, mut total_t, mut total_w, mut total_s) = (0, 0, 0, 0);
    let (mut max_t, mut max_w) = (0, 0);
    while !input.is_empty() {
        let mut words = input
            .chunks_exact(4)
            .map(|w| Id::from_le_bytes(w.try_into().unwrap()));
        let header: Vec<_> = words.by_ref().take(7).collect();
        let &[nt, ns, _, _, theory, _, nh] = header.as_slice() else {
            return Err("truncated header".into());
        };
        let n = nt as usize * 3 + ns as usize * 6 + nh as usize;
        if nt == 0 || ns == 0 || n > words.len() {
            return Err("invalid record length".into());
        }
        let terms: Vec<_> = words.by_ref().take(nt as usize * 3).collect();
        let steps: Vec<_> = words.take(ns as usize * 6).collect();
        let output =
            Output::build(theory, &terms, &steps).map_err(|e| format!("script {scripts}: {e}"))?;
        total_t += output.types.len();
        total_w += output.witnesses.len();
        total_s += output.roots.len();
        max_t = max_t.max(output.types.len());
        max_w = max_w.max(output.witnesses.len());
        output.write(&mut out)?;
        scripts += 1;
        input = &input[4 * (n + 7)..];
    }
    out.flush()?;
    eprintln!("scripts={scripts} types={total_t} witnesses={total_w} roots={total_s} max_types={max_t} max_witnesses={max_w}");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn step(prop: Id) -> [Id; 6] {
        [8, prop, NONE, NONE, 0, 0]
    }

    #[test]
    fn polymorphic_combinator_at_nat_and_prop() {
        // I False : Prop, natp (I 0) : Prop
        let terms = [
            [0, 16, 0],
            [0, 1, 0],
            [1, 0, 1],
            [0, 2, 0],
            [1, 0, 3],
            [0, 15, 0],
            [1, 5, 4],
        ];
        let out = Output::build(0, &terms.concat(), &[step(2), step(6)].concat()).unwrap();
        let mut found: Vec<_> = out
            .witnesses
            .iter()
            .filter(|w| w[0] == 0)
            .map(|w| out.types[w[1] as usize])
            .collect();
        found.sort_unstable();
        assert_eq!(found, [[PROP, PROP], [NAT, NAT]]);
    }

    #[test]
    fn parameter_identity_and_infinite_sort() {
        // Aliased parameter nodes must not allow both x : Prop and natp x.
        let terms = [[0, 0, 1], [0, 0, 1], [0, 15, 0], [1, 2, 1]];
        let err = Output::build(0, &terms.concat(), &[step(0), step(3)].concat()).err();
        assert_eq!(err, Some("sort mismatch"));
        assert_eq!(
            Output::build(0, &[0, 0, 1, 1, 0, 0], &step(1)).err(),
            Some("infinite sort")
        );
        assert!(Output::build(0, &[0, 2, 0], &step(0)).is_err());
    }

    #[test]
    fn eigenparameter_uses_theory_domain_even_when_erased() {
        // K False x and forall (K False).
        let terms = [
            [0, 17, 0],
            [0, 1, 0],
            [1, 0, 1],
            [0, 0, 1],
            [1, 2, 3],
            [0, 8, 0],
            [1, 5, 2],
        ];
        let steps = [step(4), [6, 6, 0, NONE, 0, 0]];
        for (theory, d) in [(0, NAT), (1, SET), (2, SET)] {
            let out = Output::build(theory, &terms.concat(), &steps.concat()).unwrap();
            let premise = out.witnesses[out.roots[0] as usize];
            assert_eq!(out.witnesses[premise[3] as usize][1], d);
        }
    }

    #[test]
    fn shared_tree_is_linear_in_distinct_nodes() {
        let mut terms = vec![0, 1, 0, 0, 14, 0];
        let mut p = 0;
        for _ in 0..80 {
            let i = (terms.len() / 3) as Id;
            terms.extend([1, 1, p, 1, i, p]);
            p = i + 1;
        }
        let out = Output::build(0, &terms, &[step(p), step(p)].concat()).unwrap();
        assert_eq!(out.roots[0], out.roots[1]);
        assert_eq!(out.witnesses.len(), terms.len() / 3);
    }
}
