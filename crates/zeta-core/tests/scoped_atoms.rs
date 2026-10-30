//! Untrusted import scopes need private parameter atoms.
//!
//! An imported script may use a parameter spelling that the importer already
//! uses at another sort.  `Kernel::scoped_atom` gives each import a distinct
//! atom identity, so the persistent parameter sort table cannot leak between
//! them.  The atom is an ordinary parameter for the sort gate.

use zeta_core::{ErrorKind, Kernel};

#[test]
fn scoped_atoms_are_distinct_from_the_named_atom() {
    let mut k = Kernel::new();
    let named = k.atom("a");
    let named_again = k.atom("a");
    assert_eq!(named, named_again, "named atoms are interned");

    let first = k.scoped_atom("a@lib");
    let second = k.scoped_atom("a@lib");
    assert_ne!(first, second, "every scope gets a fresh atom");
    assert_ne!(first, named, "a scoped atom never captures the named one");
    assert_eq!(k.atom_name_of(first), Some("a@lib"));
    // The scope marker is not reachable by name.
    assert_ne!(k.atom("a@lib"), first);
}

#[test]
fn scoped_atoms_get_their_own_persistent_sort() {
    let mut k = Kernel::new();
    let c = k.consts();
    let named = k.atom("a");
    let scoped = k.scoped_atom("a@lib");

    // Pin the named parameter to Nat through the sort gate.
    let natp_named = k.app(c.natp, &[named]);
    k.ensure_prop(natp_named).expect("natp(a) is well sorted");

    // A same-spelled named atom is now committed to Nat ...
    let imp = k.app(c.imp, &[named, named]);
    assert_eq!(k.ensure_prop(imp).unwrap_err().kind(), ErrorKind::IllSorted);

    // ... while the imported scope's atom may still be a Proposition.
    let imp_scoped = k.app(c.imp, &[scoped, scoped]);
    k.ensure_prop(imp_scoped)
        .expect("the scoped parameter has its own sort");
}

#[test]
fn constant_names_are_distinguished_from_parameters() {
    let k = Kernel::new();
    for name in ["False", "0", "succ", "+", "=", "→", "∀", "∃", "natp", "Φ"] {
        assert!(k.is_constant_name(name), "{name} is a constant");
    }
    for name in ["a", "P", "lib::x", "a@lib"] {
        assert!(!k.is_constant_name(name), "{name} is a parameter");
    }
}
