# ZF mathematics for proof generation

The modules are parameterized ZF scripts, also usable in ZFC. Bind free names
explicitly on `import`, or use the qualified aliases from the same import.
`$m::name` denotes a term and `@m::name` a proof. An alias application and
its unfolded predicate need not be identical: use `normalize` to unfold and
`fold_pred` to recover the application. No higher-order quantification is assumed.

## M2: sets

Read the [set index](math-set.md) or run:

```sh
python3 tools/search_library.py --theory zf --name alg_inter_union_distrib
python3 tools/replay_all.py examples/math/distribute.zp
```

`algebra/defs` names the membership graphs `Union(a,b,u)`, `Inter(a,b,u)`,
`Diff(a,b,u)`, `SymDiff(a,b,u)` and the predicates `Subset`, `Disjoint`,
`Single`, `Empty` and `Ext`. An equation of compound expressions takes one
premise per intermediate graph. [Example](../examples/math/distribute.zp):
use `fam_inter_exists` and `witness`, then apply `alg_inter_union_distrib`
and eliminate the witness. The five graphs are B∪C, A∩(B∪C), A∩B, A∩C,
and the union of the latter two. Their intermediate names are import bindings.

`family` gives membership rules, uniqueness and actual constructions. The
intersection of a family needs a nonempty witness; indexed intersection is
relative to a specified carrier and on an empty index returns that carrier.
`tuples` reuses Kuratowski pairs: projections are partial relations and
`Triple(a,b,c,t)` is left-nested. General separation laws do not introduce
an unrestricted comprehension operator.

Regenerate the two generated groups with `python3 tools/set_algebra.py` and
`python3 tools/set_family.py`. The Python `Set` operators `&`, `|`, `-`, `^`
construct proof inputs, not trusted operations. Add a law following
[the generator's examples](../tools/set_algebra_laws.py); logical rewriting,
generalization and extensionality remain explicit in the generated proof.

## Publishing

`python3 tools/build_math_catalog.py set` replays each source, checks closed
export DAGs, verifies every named use in a same-path client and runs those
clients in one batch. `--verify` compares both outputs instead of writing;
use it for independent verification, not after every edit. Cataloged names
are prefixed by group (`alg_`, `fam_`, `tuple_`). A catalog's `steps` is the
module replay length; `exact_dag` is specific to the theorem. The PA and Z0–Z4
indexes do not absorb these separate clients. For version-only releases,
`tools/refresh_catalog_versions.py` checks old digests and the previous Git
version before refreshing the metadata of unchanged catalogs; it never
validates changed statements or replaces their required replay.
