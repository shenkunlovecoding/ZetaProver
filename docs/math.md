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

## M3: functions and relations

The [function index](math-function.md) covers `rel_`, `map_` and `img_`.
`PairIn(f,x,y)` says the Kuratowski pair belongs to the graph. A function
from A to B is a relation in A×B with exactly one bounded value per input.
`map_eval_exists_unique` gives that value only with a domain proof. An inverse
relation always exists, but the inverse function package requires a bijection.

Use `map_compose_bijection_exists` for existence of a composite of two
bijections (f:A→B followed by g:B→C); `map_compose_bijection` takes the
composite graph specification as a premise. Identity, constant, piecewise,
restriction and inverse have analogous graph and existence packages.
`img_space_exists` constructs the full function space by separation from
the power set of a product. `Image(r,S,B,I)` and `Preimage(r,T,A,J)` take
the selected set first, then the output bound. [A combined proof](../examples/math/preimage_union.zp)
constructs a single object satisfying both preimage and union specifications.

Regenerate in order with `tools/math_relation.py`, `tools/math_relation_laws.py`,
`tools/math_function.py`, `tools/math_image.py` (run each with Python).
`bounded_graph` emits the Cartesian separation, coordinate transport and
two directions of the graph specification; it does not bypass the first-order
checker. Use `python3 tools/build_math_catalog.py function` to publish.

## M4: order and quotients

The [order index](math-order.md) covers 222 closed exports in 20 modules.
Every statement is relative to an explicit carrier `A` and binary relation
`R` (or `T` between two carriers); these are import parameters, not global
order symbols. `poset/` contains 8 modules and 139 exports: order axioms and
strict parts, upper/lower bounds, extrema, meet/join, lattices and complete
lattices, well-founded/well-ordered induction, and monotone, antitone,
embedding and isomorphism maps. `quotient/` contains 12 modules and 83
exports: equivalence relations, classes, blocks and partitions, construction
and projection of the quotient via separation, induction on quotient classes,
representative-independent unary and binary lifts, and materialized
projection/unary/binary graphs. The graph modules construct ZF relation sets
from first-order formulas; representative independence is proved separately
in the lift modules.

Regenerate with `python3 tools/math_order.py`, `python3 tools/math_quotient.py`
and `python3 tools/math_lift_graph.py`, then publish with
`python3 tools/build_math_catalog.py order`. `examples/math/quotient_member.zp`
is an additional client not listed by the per-module catalog.

## Publishing

`python3 tools/build_math_catalog.py set` replays each source, checks closed
export DAGs, verifies every named use in a same-path client and runs those
clients in bounded batches. `--verify` compares both outputs instead of writing;
use it for independent verification, not after every edit. Cataloged names
are prefixed by group (`alg_`, `fam_`, `tuple_`). A catalog's `steps` is the
module replay length; `exact_dag` is specific to the theorem. The PA and Z0–Z4
indexes do not absorb these separate clients. For version-only releases,
`tools/refresh_catalog_versions.py` checks old digests and the previous Git
version before refreshing the metadata of unchanged catalogs; it never
validates changed statements or replaces their required replay.
