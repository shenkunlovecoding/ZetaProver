#!/usr/bin/env python3
"""Generate ZF propositional schemas and clients. Run from the repository root.

The small backward search here only produces ordinary Zeta script. Classical
splits are explicit inputs to search and occur only in the classical module.
"""
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Expr:
    op: str
    args: tuple = ()

    def __str__(self):
        if not self.args:
            return self.op
        a, b = self.args
        return f'({a} {b} {self.op})'

    def __and__(self, other):
        return Expr('∧', (self, other))

    def __or__(self, other):
        return Expr('∨', (self, other))

    def __rshift__(self, other):
        return Expr('→', (self, other))

    def __invert__(self):
        return self >> F

    def iff(self, other):
        return Expr('=', (self, other))


P, Q, R, T, F = map(Expr, ['P', 'Q', 'R', 'T', 'False'])


@dataclass(frozen=True)
class Proof:
    rule: str
    args: tuple
    hypotheses: frozenset


def step(rule, *args):
    deps = frozenset().union(*(x.hypotheses for x in args if isinstance(x, Proof)))
    if rule == 'assume':
        deps = frozenset(args)
    if rule == 'deduct':
        deps -= {args[1]}
    return Proof(rule, args, deps)


def apply(proof, *premises):
    for premise in premises:
        proof = step('mp', premise, proof)
    return proof


def discharge(proof, antecedent):
    rule = 'deduct' if antecedent in proof.hypotheses else 'weaken'
    return step(rule, proof, antecedent)


class NoProof(Exception):
    pass


def prove(goal, facts, active=frozenset()):
    facts = facts.copy()
    # Saturate projections and forward MP before branching. Only the final
    # proof's reachable nodes are serialized, including their hypotheses.
    queue = list(facts)
    for prop in queue:
        if goal in facts:
            return facts[goal]
        if F in facts:
            return step('exfalso', facts[F], goal)
        if prop.op in ('∧', '='):
            a, b = prop.args
            kind = 'and' if prop.op == '∧' else 'iff'
            targets = (a, b) if kind == 'and' else (a >> b, b >> a)
            for side, target in zip(('left', 'right'), targets):
                if target not in facts:
                    ax = step(f'ax_{kind}_{side}', a, b)
                    facts[target] = apply(ax, facts[prop])
                    queue.append(target)
        for imp in list(facts):
            if imp.op == '→':
                a, b = imp.args
                if b not in facts and a in facts:
                    facts[b] = apply(facts[imp], facts[a])
                    queue.append(b)

    key = (goal, frozenset(facts))
    if key in active:
        raise NoProof
    active = active | {key}

    def sub(target, extra=None):
        ctx = facts if extra is None else {**facts, extra: step('assume', extra)}
        return prove(target, ctx, active)

    if goal.args:
        a, b = goal.args
        if goal.op == '→':
            return discharge(sub(b, a), a)
        if goal.op == '=':
            return step('iff_intro', sub(a >> b), sub(b >> a))
        if goal.op == '∧':
            return apply(step('ax_and_intro', a, b), sub(a), sub(b))
        for side, target in [('left', a), ('right', b)]:
            try:
                return apply(step('ax_or_intro_' + side, a, b), sub(target))
            except NoProof:
                pass
    for prop, proof in facts.items():
        if prop.op == '∨':
            a, b = prop.args
            if a not in facts and b not in facts:
                return apply(step('ax_or_elim', a, b, goal), proof,
                             sub(a >> goal), sub(b >> goal))
    for prop, proof in facts.items():
        if prop.op == '→':
            a, b = prop.args
            if b in (goal, F) and b not in facts:
                try:
                    result = apply(proof, sub(a))
                    return result if goal == b else step('exfalso', result, goal)
                except NoProof:
                    pass
    if goal == F:
        for imp in facts:
            if imp.op == '→' and imp.args[1] == ~imp.args[0]:
                atom = imp.args[0]
                if (~atom >> atom) in facts:
                    neg = sub(~atom)
                    return apply(neg, apply(facts[~atom >> atom], neg))
    raise NoProof


SCHEMAS = {
    'implication': {
        'imp_refl': P >> P,
        'imp_trans': (P >> Q) >> ((Q >> R) >> (P >> R)),
        'imp_swap': (P >> (Q >> R)) >> (Q >> (P >> R)),
        'imp_contract': (P >> (P >> Q)) >> (P >> Q),
        'imp_compose': (P >> Q) >> ((R >> P) >> (R >> Q)),
        'imp_mono': (Q >> P) >> ((R >> T) >> ((P >> R) >> (Q >> T))),
        'imp_distrib': (P >> (Q >> R)) >> ((P >> Q) >> (P >> R)),
        'curry': ((P & Q) >> R).iff(P >> (Q >> R)),
        'imp_and': (P >> (Q & R)).iff((P >> Q) & (P >> R)),
        'or_imp': ((P | Q) >> R).iff((P >> R) & (Q >> R)),
        'imp_absorb': (P & (P >> Q)).iff(P & Q),
    },
    'equivalence': {
        'iff_refl': P.iff(P),
        'iff_symm': P.iff(Q) >> Q.iff(P),
        'iff_trans': P.iff(Q) >> (Q.iff(R) >> P.iff(R)),
        'iff_def': P.iff(Q).iff((P >> Q) & (Q >> P)),
        'iff_not': P.iff(Q) >> (~P).iff(~Q),
        'iff_and': P.iff(Q) >> (R.iff(T) >> (P & R).iff(Q & T)),
        'iff_or': P.iff(Q) >> (R.iff(T) >> (P | R).iff(Q | T)),
        'iff_imp': P.iff(Q) >> (R.iff(T) >> (P >> R).iff(Q >> T)),
        'iff_congr': P.iff(Q) >> (R.iff(T) >> P.iff(R).iff(Q.iff(T))),
        'iff_of_true': P >> (Q >> P.iff(Q)),
        'iff_of_false': ~P >> (~Q >> P.iff(Q)),
    },
    'lattice': {
        'and_comm': (P & Q).iff(Q & P),
        'or_comm': (P | Q).iff(Q | P),
        'and_assoc': ((P & Q) & R).iff(P & (Q & R)),
        'or_assoc': ((P | Q) | R).iff(P | (Q | R)),
        'and_idem': (P & P).iff(P),
        'or_idem': (P | P).iff(P),
        'and_absorb': (P & (P | Q)).iff(P),
        'or_absorb': (P | (P & Q)).iff(P),
        'and_distrib_left': (P & (Q | R)).iff((P & Q) | (P & R)),
        'or_distrib_left': (P | (Q & R)).iff((P | Q) & (P | R)),
        'and_distrib_right': ((P | Q) & R).iff((P & R) | (Q & R)),
        'or_distrib_right': ((P & Q) | R).iff((P | R) & (Q | R)),
        'and_false': (P & F).iff(F),
        'or_false': (P | F).iff(P),
        'and_true': (P & ~F).iff(P),
        'or_true': (P | ~F).iff(~F),
        'and_mono': (P >> Q) >> ((R >> T) >> ((P & R) >> (Q & T))),
        'or_mono': (P >> Q) >> ((R >> T) >> ((P | R) >> (Q | T))),
    },
    'negation': {
        'double_neg_intro': P >> ~~P,
        'triple_neg': (~~~P).iff(~P),
        'contrapose': (P >> Q) >> (~Q >> ~P),
        'contradiction': (P & ~P).iff(F),
        'absurd': P >> (~P >> Q),
        'not_or': (~(P | Q)).iff(~P & ~Q),
        'not_and': (~(P & Q)).iff(P >> ~Q),
        'not_and_of_or_not': (~P | ~Q) >> ~(P & Q),
        'not_imp_not': (P >> ~Q).iff(Q >> ~P),
        'not_imp': (~(P >> Q)).iff(~~P & ~Q),
        'not_iff_self': ~(P.iff(~P)),
        'not_false': ~F,
        'iff_false': P.iff(F).iff(~P),
        'iff_true': P.iff(~F).iff(P),
    },
    'cases': {
        'cases': (P >> R) >> ((Q >> R) >> ((P | Q) >> R)),
        'resolve_left': (P | Q) >> (~P >> Q),
        'resolve_right': (P | Q) >> (~Q >> P),
        'resolution': (P | Q) >> ((~P | R) >> (Q | R)),
        'dilemma': (P | Q) >> ((P >> R) >> ((Q >> T) >> (R | T))),
        'decidable_cases': (P | ~P) >> ((P >> Q) >> ((~P >> Q) >> Q)),
    },
    'classical': {
        'double_neg_elim': ~~P >> P,
        'double_neg': (~~P).iff(P),
        'by_cases': (P >> Q) >> ((~P >> Q) >> Q),
        'by_contradiction': (~P >> P) >> P,
        'contrapose_iff': (P >> Q).iff(~Q >> ~P),
        'de_morgan_and': (~(P & Q)).iff(~P | ~Q),
        'material_imp': (P >> Q).iff(~P | Q),
        'negated_imp': (~(P >> Q)).iff(P & ~Q),
        'peirce': ((P >> Q) >> P) >> P,
        'imp_or': (P >> (Q | R)).iff((P >> Q) | (P >> R)),
        'not_iff': (~P.iff(Q)).iff(P.iff(~Q)),
        'excluded_middle': (P | ~P).iff(~F),
    },
}


def emit(lines, name, proof):
    refs = {}

    def render(node):
        if isinstance(node, Expr):
            return str(node)
        if node not in refs:
            args = ', '.join(map(render, node.args))
            label = name if node is proof else f's{len(lines)}'
            lines.append(f'{label} = {node.rule}({args})')
            refs[node] = '@' + label
        return refs[node]

    render(proof)


def generate(module, schemas):
    params = {'P': '(x a ∈)', 'Q': '(x b ∈)', 'R': '(x c ∈)', 'T': '(x d ∈)'}
    display = ' '.join(map(str, schemas.values()))
    bindings = ', '.join(f'{k} := {v}' for k, v in params.items() if k in display)
    path = f'library/foundation/logic/{module}.zp'
    header = ['# Generated by tools/generate_logic.py', 'theory zf']
    library = header.copy()
    client = header + [f'import lib = "../../../{path}" ({bindings})']
    for suffix, goal in schemas.items():
        name = 'logic_' + suffix
        facts = {}
        if module == 'classical':
            facts = {x | ~x: step('ax_lem', x) for x in [P, Q] if str(x) in str(goal)}
        try:
            proof = prove(goal, facts)
        except NoProof:
            raise ValueError(f'Could not prove {name}: {goal}') from None
        assert not proof.hypotheses, name
        library.extend(['', f'# {name} {goal}'])
        emit(library, name, proof)
        concrete = str(goal)
        for k, v in params.items():
            concrete = concrete.replace(k, v)
        # An identity implication checks each instantiated formula exactly via MP.
        client.extend(['', f'term expected_{suffix} = {concrete}',
                       f'h_{suffix} = assume($expected_{suffix})',
                       f'id_{suffix} = deduct(@h_{suffix}, $expected_{suffix})',
                       f'use_{suffix} = mp(@lib::{name}, @id_{suffix})'])
    library.append(f'check {goal}')
    client.append(f'check {concrete}')
    for root, lines in [('library', library), ('examples', client)]:
        dest = Path(root, 'foundation', 'logic', module + '.zp')
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text('\n'.join(lines) + '\n', encoding='utf-8')


if __name__ == '__main__':
    for module, schemas in SCHEMAS.items():
        generate(module, schemas)
    print(sum(map(len, SCHEMAS.values())), 'logic exports')
