//! Hash-consed term arena.
//!
//! A term is one of:
//!
//! * `Atom(a)` — an atomic constant/operator such as `0`, `+`, `natp`, `Φ`.
//! * `App(a, [t1, ..., tn])` — the curried application `a(t1, ..., tn)`.
//!
//! Every application node has an *atomic* head.  Applying a compound term to
//! more arguments extends the argument list of its head, because application is
//! curried:
//!
//! ```text
//! app(App(f, [x]), [y]) == App(f, [x, y])
//! ```
//!
//! This canonical form is what makes the RPN surface syntax unambiguous and,
//! together with hash-consing, makes structural equality an integer comparison.
//! It is a *representation* choice, not a reduction rule: the kernel never
//! rewrites or normalises terms on its own.

use std::collections::HashMap;
use std::fmt;
use std::sync::atomic::{AtomicU32, Ordering};

static NEXT_ARENA_ID: AtomicU32 = AtomicU32::new(1);

/// Identifier of an interned atom name.
///
/// The identifier records the arena that created it.  Passing an identifier to
/// a different arena is a programming error and panics rather than silently
/// reinterpreting it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct AtomId {
    arena: u32,
    index: u32,
}

impl AtomId {
    /// Zero-based index of this atom in its arena.
    pub fn index(self) -> usize {
        self.index as usize
    }

    fn new(arena: u32, index: u32) -> Self {
        Self { arena, index }
    }
}

impl fmt::Debug for AtomId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "AtomId({}:{})", self.arena, self.index)
    }
}

/// Identifier of an interned term.
///
/// The identifier records the arena that created it.  Passing an identifier to
/// a different arena is a programming error and panics rather than silently
/// reinterpreting it; the [`crate::Kernel`] additionally tags theorems with a
/// kernel id, so theorems cannot cross kernel boundaries either.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TermId {
    arena: u32,
    index: u32,
}

impl TermId {
    /// Zero-based index of this term in its arena.
    pub fn index(self) -> usize {
        self.index as usize
    }

    fn new(arena: u32, index: u32) -> Self {
        Self { arena, index }
    }
}

impl fmt::Debug for TermId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "TermId({}:{})", self.arena, self.index)
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum Node {
    Atom(AtomId),
    App(AtomId, Vec<TermId>),
}

/// Interner for atoms and terms.
///
/// Structurally equal terms receive the same [`TermId`]; structural equality is
/// therefore exactly identifier equality.  The arena never forgets a term.
pub struct Arena {
    id: u32,
    atom_names: Vec<String>,
    atom_ids: HashMap<String, AtomId>,
    terms: Vec<Node>,
    term_ids: HashMap<Node, TermId>,
}

impl Default for Arena {
    fn default() -> Self {
        Self::new()
    }
}

impl Arena {
    /// Creates an empty arena.
    pub fn new() -> Self {
        Self {
            id: NEXT_ARENA_ID.fetch_add(1, Ordering::Relaxed),
            atom_names: Vec::new(),
            atom_ids: HashMap::new(),
            terms: Vec::new(),
            term_ids: HashMap::new(),
        }
    }

    /// The unique identifier of this arena.
    pub fn id(&self) -> u32 {
        self.id
    }

    fn assert_term(&self, term: TermId) {
        assert_eq!(term.arena, self.id, "term id belongs to a different arena");
    }

    fn assert_atom(&self, atom: AtomId) {
        assert_eq!(atom.arena, self.id, "atom id belongs to a different arena");
    }

    fn node(&self, term: TermId) -> &Node {
        self.assert_term(term);
        &self.terms[term.index as usize]
    }

    /// Interns an atom name and returns the corresponding atomic term.
    pub fn atom(&mut self, name: &str) -> TermId {
        let atom = self.atom_id(name);
        self.intern(Node::Atom(atom))
    }

    /// Creates an **unregistered** atom term for untrusted binder elaboration.
    ///
    /// The name is recorded for debugging but is deliberately *not* entered
    /// into the atom-name table.  A later [`Arena::atom`] with the same string
    /// therefore creates a distinct [`AtomId`], so a bound-variable
    /// placeholder can never be captured by a free atom that happens to have
    /// the same textual name.
    pub fn fresh_atom(&mut self, hint: &str) -> TermId {
        let index = self.atom_names.len() as u32;
        let name = format!("{hint}#{index}");
        let atom = AtomId::new(self.id, index);
        self.atom_names.push(name);
        self.intern(Node::Atom(atom))
    }

    /// Creates an **unregistered** atom with the exact display name given.
    ///
    /// Like [`Arena::fresh_atom`] the atom is not entered into the atom-name
    /// table, so it is distinct from every atom that [`Arena::atom`] can
    /// return for the same string.  The caller is responsible for choosing a
    /// display name that is unique inside the scope that will print it;
    /// untrusted import scoping uses `parameter@import` for this.
    pub fn scoped_atom(&mut self, name: &str) -> TermId {
        let index = self.atom_names.len() as u32;
        let atom = AtomId::new(self.id, index);
        self.atom_names.push(name.to_owned());
        self.intern(Node::Atom(atom))
    }

    /// Interns an atom name and returns its identifier.
    pub fn atom_id(&mut self, name: &str) -> AtomId {
        if let Some(&id) = self.atom_ids.get(name) {
            return id;
        }
        let id = AtomId::new(self.id, self.atom_names.len() as u32);
        self.atom_names.push(name.to_owned());
        self.atom_ids.insert(name.to_owned(), id);
        id
    }

    /// Builds the application `head(args...)`.
    ///
    /// If `head` is itself an application, the new arguments are appended to its
    /// argument list (currying).  An empty argument list returns `head`.
    pub fn app(&mut self, head: TermId, args: &[TermId]) -> TermId {
        self.assert_term(head);
        for arg in args {
            self.assert_term(*arg);
        }
        if args.is_empty() {
            return head;
        }
        // Clone the (small) node so that the mutable borrow below is unambiguous.
        let node = self.node(head).clone();
        match node {
            Node::Atom(atom) => self.intern_app(atom, args.to_vec()),
            Node::App(atom, mut existing) => {
                existing.extend_from_slice(args);
                self.intern_app(atom, existing)
            }
        }
    }

    /// Builds an application headed by a known atom identifier.
    pub(crate) fn app_atom(&mut self, head: AtomId, args: &[TermId]) -> TermId {
        self.assert_atom(head);
        for arg in args {
            self.assert_term(*arg);
        }
        if args.is_empty() {
            return self.intern(Node::Atom(head));
        }
        self.intern_app(head, args.to_vec())
    }

    pub(crate) fn replace_arg(&mut self, parent: TermId, index: usize, child: TermId) -> TermId {
        self.assert_term(child);
        let (head, args) = self
            .as_app(parent)
            .expect("rewrite path through application");
        let mut args = args.to_vec();
        args[index] = child;
        self.intern_app(head, args)
    }

    fn intern_app(&mut self, head: AtomId, args: Vec<TermId>) -> TermId {
        self.intern(Node::App(head, args))
    }

    fn intern(&mut self, node: Node) -> TermId {
        if let Some(&id) = self.term_ids.get(&node) {
            return id;
        }
        let id = TermId::new(self.id, self.terms.len() as u32);
        self.terms.push(node.clone());
        self.term_ids.insert(node, id);
        id
    }

    /// Returns the shape of an application node, if `term` is one.
    pub fn as_app(&self, term: TermId) -> Option<(AtomId, &[TermId])> {
        match self.node(term) {
            Node::App(head, args) => Some((*head, args)),
            Node::Atom(_) => None,
        }
    }

    /// Returns the atom identifier if `term` is atomic.
    pub fn as_atom(&self, term: TermId) -> Option<AtomId> {
        match self.node(term) {
            Node::Atom(atom) => Some(*atom),
            Node::App(..) => None,
        }
    }

    /// Returns the name of an atom.
    pub fn atom_name(&self, atom: AtomId) -> &str {
        self.assert_atom(atom);
        &self.atom_names[atom.index as usize]
    }

    /// Returns the name of an atomic term.
    pub fn term_atom_name(&self, term: TermId) -> Option<&str> {
        self.as_atom(term).map(|a| self.atom_name(a))
    }

    /// Renders a term in canonical RPN list syntax: `(arg1 ... argn head)`.
    pub fn rpn(&self, term: TermId) -> String {
        let mut out = String::new();
        self.write_rpn(term, &mut out);
        out
    }

    fn write_rpn(&self, term: TermId, out: &mut String) {
        match self.node(term) {
            Node::Atom(atom) => out.push_str(self.atom_name(*atom)),
            Node::App(head, args) => {
                out.push('(');
                for (i, arg) in args.iter().enumerate() {
                    if i > 0 {
                        out.push(' ');
                    }
                    self.write_rpn(*arg, out);
                }
                if !args.is_empty() {
                    out.push(' ');
                }
                out.push_str(self.atom_name(*head));
                out.push(')');
            }
        }
    }

    /// Number of distinct terms interned so far (including atoms).
    pub fn term_count(&self) -> usize {
        self.terms.len()
    }

    /// Number of distinct atom names interned so far.
    pub fn atom_count(&self) -> usize {
        self.atom_names.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hash_consing_makes_structural_equality_id_equality() {
        let mut a = Arena::new();
        let zero = a.atom("0");
        let plus = a.atom("+");
        let t1 = a.app(plus, &[zero, zero]);
        let t2 = a.app(plus, &[zero, zero]);
        assert_eq!(t1, t2);
        assert_eq!(a.term_count(), 3);
    }

    #[test]
    fn application_is_curried_and_flattened() {
        let mut a = Arena::new();
        let phi = a.atom("Φ");
        let f = a.atom("f");
        let g = a.atom("g");
        let h = a.atom("h");
        let x = a.atom("x");
        let partial = a.app(phi, &[f, g, h]);
        let full = a.app(partial, &[x]);
        let direct = a.app(phi, &[f, g, h, x]);
        assert_eq!(full, direct);
        assert_eq!(a.rpn(full), "(f g h x Φ)");
    }

    #[test]
    fn rpn_is_postfix_with_head_last() {
        let mut a = Arena::new();
        let zero = a.atom("0");
        let plus = a.atom("+");
        let eq = a.atom("=");
        let sum = a.app(plus, &[zero, zero]);
        let prop = a.app(eq, &[sum, zero]);
        assert_eq!(a.rpn(prop), "((0 0 +) 0 =)");
    }

    #[test]
    #[should_panic(expected = "different arena")]
    fn cross_arena_term_ids_are_detected() {
        let mut first = Arena::new();
        let term = first.atom("x");
        let mut second = Arena::new();
        second.atom("y");
        let _ = second.rpn(term);
    }

    #[test]
    #[should_panic(expected = "different arena")]
    fn cross_arena_atom_ids_are_detected() {
        let mut first = Arena::new();
        let atom = first.atom_id("x");
        let second = Arena::new();
        let _ = second.atom_name(atom);
    }

    #[test]
    fn fresh_atoms_are_not_reachable_by_name() {
        let mut a = Arena::new();
        let fresh = a.fresh_atom("x");
        let name = a.term_atom_name(fresh).expect("fresh atom name").to_owned();
        let by_name = a.atom(&name);
        assert_ne!(fresh, by_name);
        assert_eq!(a.rpn(fresh), name);
        assert_eq!(a.rpn(by_name), name);
    }

    #[test]
    fn empty_application_returns_head() {
        let mut a = Arena::new();
        let x = a.atom("x");
        assert_eq!(a.app(x, &[]), x);
    }
}
