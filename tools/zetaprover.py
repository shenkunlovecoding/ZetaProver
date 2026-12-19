"""Untrusted Python DSL for flat ZetaProver scripts. See docs/python-dsl.md."""
from contextlib import contextmanager
from dataclasses import dataclass, field
from functools import wraps
import os
from pathlib import Path
import re

if __package__:
    from .zp_proof import Script, client, compact, emit
else:
    from zp_proof import Script, client, compact, emit


# Immutable source trees. Strings are atoms, not fragments to be reparsed.
def app(f, x): return x, f
def mem(a, b): return a, b, '∈'
def imp(a, b): return a, b, '→'
def eq(a, b): return a, b, '='
def pair(a, b): return a, b, '∧'
def either(a, b): return a, b, '∨'
def neg(a): return imp(a, 'False')
def all_(x, p): return x, p, '∀'
def ex(x, p): return x, p, '∃'


def render(p):
    if isinstance(p, str):
        return p
    if len(p) == 2:
        return f'({render(p[0])} {render(p[1])})'
    a, b, op = p
    if op in ('∀', '∃'):
        return f'((λ{a}. {render(b)}) {op})'
    return f'({render(a)} {render(b)} {op})'


def free(p):
    if isinstance(p, str):
        return set() if p == 'False' else {p}
    if len(p) == 2:
        return free(p[0]) | free(p[1])
    a, b, op = p
    if op in ('∀', '∃'):
        return free(b) - {a}
    return free(a) | free(b)


def sub(p, x, y):
    """Instantiate a free atom, rejecting capture instead of guessing a fresh name."""
    if isinstance(p, str):
        return y if p == x else p
    if len(p) == 2:
        return tuple(sub(part, x, y) for part in p)
    a, b, op = p
    if op in ('∀', '∃'):
        if a == x:
            return p
        if a in free(y) and x in free(b):
            raise ValueError(f'substituting {x} would capture {a}')
        return a, sub(b, x, y), op
    return sub(a, x, y), sub(b, x, y), op


def _parts(p, op):
    if not isinstance(p, tuple) or len(p) != 3 or p[2] != op:
        raise ValueError(f'expected {op}, got {p!r}')
    return p[:2]


@dataclass
class Fact:
    """Source reference with an expected proposition, not a checked theorem."""
    p: object
    ref: str
    _owner: object


def theory(name):
    """Turn a function taking a Proof first into a reusable module factory."""
    def decorate(build):
        @wraps(build)
        def generate(*args, **kwargs):
            proof = Proof(name)
            build(proof, *args, **kwargs)
            return proof
        return generate
    return decorate


@dataclass
class _Block:
    hyps: tuple[Fact, ...]
    result: Fact | None = field(init=False, default=None)
    _body: Fact | None = field(init=False, default=None)

    def show(self, fact):
        if self._body is not None:
            raise ValueError('block already has a conclusion')
        if not isinstance(fact, Fact):
            raise TypeError('show expects a Fact')
        self._body = fact

    def conclusion(self):
        if self._body is None:
            raise ValueError('missing show(fact) in proof block')
        return self._body


class Proof:
    _client_style = 'direct'

    def __init__(self, theory='zf', *, header=()):
        self._script = Script(theory, header=header)
        self.lines = self._script.lines
        self.exports = {}
        self._terms = {}
        self._n = 0

    @contextmanager
    def theorem(self, name, *premises):
        block = _Block(tuple(self.assume(p) for p in premises))
        yield block
        block.result = self.publish(name, block.conclusion(), *block.hyps)

    @contextmanager
    def assuming(self, *premises):
        block = _Block(tuple(self.assume(p) for p in premises))
        yield block
        block.result = self.intro(block.conclusion(), *block.hyps)

    @contextmanager
    def witness(self, h, x):
        block = _Block((self.open(h, x),))
        yield block
        block.result = self.close(h, x, block.conclusion())

    def term(self, p):
        if isinstance(p, str):
            return p
        if p not in self._terms:
            name = f'T{len(self._terms)}'
            self.lines.append(f'private term {name} = {render(p)}')
            self._terms[p] = '$' + name
        return self._terms[p]

    def _ref(self, h):
        if h._owner is not self:
            raise ValueError('fact belongs to another proof')
        return h.ref

    def step(self, p, rule, *args):
        """Escape hatch: supply the expected result of any native rule or macro."""
        args = [self._ref(x) if isinstance(x, Fact) else self.term(x) for x in args]
        self._n += 1
        ref = self._script.step(rule, *args, name=f'h{self._n}')
        return Fact(p, ref, self)

    def assume(self, p):
        return self.step(p, 'assume', p)

    def apply(self, h, *args):
        p = h.p
        for arg in args:
            if isinstance(arg, Fact):
                premise, p = _parts(p, '→')
                if premise != arg.p:
                    raise ValueError(f'expected {premise!r}, got {arg.p!r}')
            else:
                x, body = _parts(p, '∀')
                p = sub(body, x, arg)
        return self.step(p, 'specialize', h, *args) if args else h

    def ax(self, p, rule, args, *facts):
        schema = p
        for h in reversed(facts):
            schema = imp(h.p, schema)
        return self.apply(self.step(schema, 'ax_' + rule, *args), *facts)

    def intro(self, h, *hyps):
        for hyp in reversed(hyps):
            h = self.step(imp(hyp.p, h.p), 'deduct_hyp', h, hyp)
        return h

    def gen(self, x, h):
        return self.step(all_(x, h.p), 'generalize', x, h)

    def conj(self, h, k):
        return self.ax(pair(h.p, k.p), 'and_intro', [h.p, k.p], h, k)

    def proj(self, h, n):
        sides = _parts(h.p, '∧')
        return self.ax(sides[n], ('and_left', 'and_right')[n], sides, h)

    def split(self, h):
        return self.proj(h, 0), self.proj(h, 1)

    def iff(self, h, k):
        a, b = _parts(h.p, '→')
        if k.p != imp(b, a):
            raise ValueError('expected converse implications')
        return self.step(eq(a, b), 'iff_intro', h, k)

    def via(self, h, k):
        a, b = _parts(h.p, '=')
        if k.p == a:
            return self.ax(b, 'iff_left', [a, b], h, k)
        if k.p == b:
            return self.ax(a, 'iff_right', [a, b], h, k)
        raise ValueError('neither side matches')

    def spec(self, h, x, k):
        return self.via(self.apply(h, x), k)

    def open(self, h, x):
        v, body = _parts(h.p, '∃')
        return self.step(sub(body, v, x), 'witness', h, x)

    def close(self, h, x, k):
        _parts(h.p, '∃')
        return self.step(k.p, 'finish_witness', h, x, k)

    def exists(self, p, x, k):
        v, body = _parts(p, '∃')
        if sub(body, v, x) != k.p:
            raise ValueError('witness does not match predicate')
        return self.step(p, 'exists_intro', f'(λ{v}. {render(body)})', x, k)

    def publish(self, name, h, *hyps):
        """Discharge premises in signature order and name the final step."""
        if not re.fullmatch(r'[A-Za-z_]\w*', name) or re.fullmatch(r'h\d+', name) or name in self.exports:
            raise ValueError(f'invalid or reserved export: {name}')
        out = self.intro(h, *hyps)
        if self._ref(out)[1:] in self.exports:
            raise ValueError('step already published')
        out.ref = self._script.rename_last(out.ref, name)
        self.exports[name] = out.p
        return out

    def source(self):
        if not self.exports:
            raise ValueError('publish a conclusion first')
        goal = next(reversed(self.exports.values()))
        return '\n'.join([*compact(self.lines, self.exports), 'check ' + render(goal), ''])

    def write(self, path, *, example=None, params=None):
        """Write a module and optionally a client importing all its exports."""
        path = Path(path)
        if example is not None and path.resolve() == Path(example).resolve():
            raise ValueError('module and client need distinct paths')
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(self.source(), encoding='utf-8')
        if example is not None:
            example = Path(example)
            if params is None:
                params = sorted(set().union(*(free(p) for p in self.exports.values())))
            relative = Path(os.path.relpath(path, example.parent)).as_posix()
            goals = [(name, render(p)) for name, p in self.exports.items()]
            emit(example, client(self._script.theory, relative, params, goals,
                                 style=self._client_style))
