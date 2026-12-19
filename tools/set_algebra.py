"""Generate ZF set algebra from pointwise propositional proofs.

A set expression names a *graph*, not a fresh kernel function. Given its
membership equations, fold the proof of an expanded tautology back at exact
subtrees, generalize x and apply extensionality for object equalities.
"""
from dataclasses import dataclass
import re
from pathlib import Path
from generate_logic import Expr, F, NoProof, step, prove
from set_algebra_laws import laws
from zp_proof import emit

ROOT = Path(__file__).resolve().parents[1]
BASE = Path('math/set/algebra')
LIB, EX = (ROOT / d / BASE for d in ('library', 'examples'))


def mem(name):
    return Expr(f'(x {name} ∈)')


def op(name, p, q):
    return {'Union': p | q, 'Inter': p & q, 'Diff': p & ~q,
            'SymDiff': (p & ~q) | (q & ~p)}[name]


def condition(name, *args):
    p = mem(args[0])
    if name == 'Empty':
        return ~p
    q = mem(args[1])
    if name == 'Single':
        return q.iff(Expr(f'(x {args[0]} =)'))
    if name == 'Subset':
        return p >> q
    if name == 'Disjoint':
        return ~(p & q)
    if name == 'Ext':
        return p.iff(q)
    return mem(args[2]).iff(op(name, p, q))


def forall(prop):
    return f'((λx. {prop}) ∀)'


@dataclass(frozen=True)
class Set:
    name: str
    args: tuple = ()

    def __and__(self, b):
        return Set('Inter', (self, b))

    def __or__(self, b):
        return Set('Union', (self, b))

    def __sub__(self, b):
        return Set('Diff', (self, b))

    def __xor__(self, b):
        return Set('SymDiff', (self, b))

    def expanded(self):
        if self.name == 'Empty':
            return F
        if self.name == 'Single':
            return Expr(f'(x {self.args[0].name} =)')
        if not self.args:
            return mem(self.name)
        return op(self.name, *(arg.expanded() for arg in self.args))

    def __str__(self):
        if not self.args:
            return self.name
        if self.name == 'Single':
            return '{' + str(self.args[0]) + '}'
        sign = {'Union': '∪', 'Inter': '∩', 'Diff': '∖', 'SymDiff': '△'}[self.name]
        return f'({self.args[0]} {sign} {self.args[1]})'


a, b, c, d = map(Set, 'abcd')
empty = Set('Empty')
single = Set('Single', (Set('z'),))


class Derivation:
    def __init__(self, lines):
        self.lines = lines
        self.names = {}
        self.unfolded = {}
        self.premises = []
        self.refs = {}

    def add(self, rule, *args):
        name = 's' + str(len(self.lines))
        self.lines.append(f"{name} = {rule}({', '.join(map(str, args))})")
        return '@' + name

    def render(self, proof):
        if isinstance(proof, Expr):
            return str(proof)
        if proof.rule == 'input':
            return proof.args[0]
        if proof not in self.refs:
            self.refs[proof] = self.add(proof.rule, *map(self.render, proof.args))
        return self.refs[proof]

    def predicate(self, name, *args):
        return f"({' '.join(args)} $defs::{name})"

    def assume(self, name, *args):
        prop = self.predicate(name, *args)
        self.premises.append(prop)
        hyp = self.add('assume', prop)
        return self.add('inst', self.add('normalize', hyp), 'x')

    def object(self, expr):
        if not expr.args and expr != empty:
            return expr.name
        if expr in self.names:
            return self.names[expr]
        args = [self.object(arg) for arg in expr.args]
        name = f'u{len(self.names)}'
        self.names[expr] = name
        point = self.assume(expr.name, *args, name)
        if expr == empty:
            rev = self.add('ax_false_elim', mem(name))
            point = self.add('iff_intro', point, rev)
            rhs = F
        else:
            rhs = condition(expr.name, *args, name).args[1]
        sym = self.add('ax_eq_sym', mem(name), rhs)
        self.unfolded[expr] = self.add('mp', point, sym)
        return name

    def fold(self, ref, expr, path):
        if expr not in self.unfolded:
            return ref
        if expr.args and expr != single:
            left, right = expr.args
            if expr.name == 'SymDiff':
                for i, child in enumerate((left, right)):
                    ref = self.fold(ref, child, path + (i, 0))
                    ref = self.fold(ref, child, path + (1-i, 1, 0))
            else:
                ref = self.fold(ref, left, path + (0,))
                end = (1, 0) if expr.name == 'Diff' else (1,)
                ref = self.fold(ref, right, path + end)
        loc = '(' + ' '.join(map(str, path)) + ')'
        return self.add('rewrite_at', self.unfolded[expr], ref, loc)

    def theorem(self, label, kind, exprs, guards):
        self.lines.append(f"# {kind}({', '.join(map(str, exprs))})")
        facts = {}
        for guard in guards:
            relation, *args = guard
            if relation in ('Mem', 'NotMem'):
                # Turn z∈A (or its negation) into x=z → x∈A for the
                # propositional solver. Equality transport is kernel-checked.
                target = mem(args[0])
                if relation == 'NotMem':
                    target = ~target
                premise = str(target).replace('(x ', '(z ')
                self.premises.append(premise)
                h = self.add('assume', premise)
                eq = self.add('assume', '(x z =)')
                rev = self.add('mp', eq, self.add('ax_eq_sym', 'x', 'z'))
                value = self.add('rewrite', rev, h)
                imp = self.add('deduct_hyp', value, eq)
                facts[single.expanded() >> target] = step('input', imp)
            else:
                facts[condition(*guard)] = step('input', self.assume(relation, *args))
        names = [self.object(expr) for expr in exprs]
        p, *tail = [expr.expanded() for expr in exprs]
        if kind == 'Empty':
            goal = ~p
        else:
            q, = tail
            goal = {'Ext': p.iff(q), 'Subset': p >> q, 'Disjoint': ~(p & q)}[kind]
        ref = self.render(pointwise(goal, facts))
        for i, expr in enumerate(exprs):
            ref = self.fold(ref, expr, (0, i) if kind == 'Disjoint' else (i,))
        point = condition(kind, *names)
        ref = self.add('generalize_as', f'(λx. {point})', 'x', ref)
        pred = self.predicate(kind, *names)
        norm = self.add('normalize_term_eq', pred)
        sym = self.add('ax_eq_sym', pred, forall(point))
        rev = self.add('mp', norm, sym)
        ref = self.add('rewrite', rev, ref)
        conclusion = pred
        if kind == 'Ext':
            ref = self.add('mp', ref, self.add('ax_ext', *names))
            conclusion = f'({names[0]} {names[1]} =)'
        for premise in reversed(self.premises):
            ref = self.add('deduct', ref, premise)
            conclusion = f'({premise} {conclusion} →)'
        self.lines[-1] = self.lines[-1].replace(ref[1:] + ' =', label + ' =', 1)
        return conclusion


def pointwise(goal, facts):
    try:
        return prove(goal, facts)
    except NoProof:
        # Add only the excluded middles actually used by the derivation.
        enriched = dict(facts)
        for atom in (mem('a'), mem('b'), mem('c'), mem('d'), single.expanded()):
            if str(atom) in str(goal):
                enriched[atom | ~atom] = step('ax_lem', atom)
        return prove(goal, enriched)


def generate(module, laws):
    lines = ['# Generated by tools/set_algebra.py', 'theory zf', 'import defs = "defs.zp"']
    uses = []
    for suffix, kind, args, guards in laws:
        label = 'alg_' + suffix
        try:
            formula = Derivation(lines).theorem(label, kind, args, guards)
        except NoProof:
            raise ValueError(f'cannot derive {label}') from None
        uses.append((label, formula))
    lines.append('check ' + formula)
    emit(LIB / f'{module}.zp', lines)
    client = ['# Each implication identity checks a named theorem against its full statement.',
              'theory zf', f'import lib = "../../../../library/{BASE}/{module}.zp"']
    for label, formula in uses:
        expected = re.sub(r'\b([abcdz]|u\d+)\b', r'$lib::\1', formula.replace('$defs::', '$lib::defs::'))
        key = label[4:]
        client += [f'term want_{key} = {expected}', f'h_{key} = assume($want_{key})',
                   f'id_{key} = deduct_hyp(@h_{key}, @h_{key})', f'use_{key} = mp(@lib::{label}, @id_{key})']
    client.append(f'check $want_{key}')
    emit(EX / f'{module}.zp', client)


def definitions():
    lines = ['# Generated by tools/set_algebra.py', 'theory zf']
    for name, args in [('Subset', 'ab'), ('Disjoint', 'ab'), ('Ext', 'ab'), ('Empty', 'e'),
                       ('Single', 'as'), ('Inter', 'abu'), ('Union', 'abu'), ('Diff', 'abu'), ('SymDiff', 'abu')]:
        bind = ''.join(f'λ{arg}. ' for arg in args)
        lines.append(f'term {name} = {bind}{forall(condition(name, *args))}')
    lines += ['h = assume((x a ∈))', 'r = deduct_hyp(@h, @h)', 'alg_subset_refl = generalize(x, @r)',
              'check ((λx. ((x a ∈) (x a ∈) →)) ∀)']
    emit(LIB / 'defs.zp', lines)
    emit(EX / 'defs.zp', ['theory zf', f'import lib = "../../../../library/{BASE}/defs.zp" (a := d)',
                           'example = inst(@lib::alg_subset_refl, y)', 'check ((y d ∈) (y d ∈) →)'])


if __name__ == '__main__':
    definitions()
    grouped = laws(a, b, c, d, empty, single)
    for module, entries in grouped.items():
        generate(module, entries)
    print(f'{1 + sum(map(len, grouped.values()))} algebra exports')
