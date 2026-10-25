use zeta_core::{ErrorKind, Kernel};

#[test]
fn s_schema_supports_nat_prop_and_function_results() {
    let mut k = Kernel::new();
    let c = k.consts();
    let thm = k.ax_s(c.plus, c.comb_i, c.zero).unwrap();
    assert!(thm.is_closed());
    assert_eq!(k.rpn(thm.prop()), "((+ I 0 S) (0 (0 I) +) =)");
    let prop = k.ax_s(c.imp, c.comb_i, c.falsity).unwrap();
    assert!(prop.is_closed());
    // K x (I x) = x, where x itself is a function.
    let function = k.ax_s(c.comb_k, c.comb_i, c.succ).unwrap();
    let applied = k.congr(&function, c.zero).unwrap();
    assert!(applied.is_closed());
}

#[test]
fn rejected_s_instance_rolls_back_and_s_is_reserved() {
    let mut k = Kernel::new();
    let c = k.consts();
    let x = k.atom("x");
    let nx = k.app(c.natp, &[x]);
    assert_eq!(
        k.ax_s(c.plus, c.comb_i, nx).unwrap_err().kind(),
        ErrorKind::IllSorted
    );
    assert!(k.assume(x).is_ok(), "failed axiom must not pin x to Nat");
    let pred = k.app(c.comb_k, &[c.falsity]);
    let instance = k.app(pred, &[c.comb_s]);
    let h = k.assume(instance).unwrap();
    assert_eq!(
        k.forall_intro(pred, c.comb_s, &h).unwrap_err().kind(),
        ErrorKind::NotAParameter
    );
}

#[test]
fn fork_query_is_read_only_and_requires_known_nat_input() {
    let mut k = Kernel::new();
    let c = k.consts();
    let x = k.fresh_atom("x");
    let nx = k.app(c.natp, &[x]);
    assert!(k.term_is_nat_predicate_body(nx, x));
    assert!(
        k.assume(x).is_ok(),
        "query must not persist its Nat binding"
    );
    let p = k.fresh_atom("p");
    let body = k.app(c.imp, &[p, p]);
    assert!(!k.term_is_nat_predicate_body(body, p));
    let unknown = k.fresh_atom("unknown");
    let eq = k.app(c.eq, &[unknown, unknown]);
    assert!(!k.term_is_nat_predicate_body(eq, unknown));
    let bad = k.app(c.zero, &[unknown]);
    assert!(!k.term_is_nat_predicate_body(bad, unknown));
    let nx = k.app(c.natp, &[unknown]);
    assert!(k.assume(nx).is_ok());
}

#[test]
fn atom_term_recovers_fresh_identity_without_registering_the_name() {
    let mut k = Kernel::new();
    let fresh = k.fresh_atom("f");
    let atom = k.as_atom(fresh).unwrap();
    assert_eq!(k.atom_term(atom), fresh);
    let name = k.atom_name(atom).to_owned();
    assert_ne!(k.atom(&name), fresh);
}
