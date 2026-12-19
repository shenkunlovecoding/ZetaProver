"""Small source backend shared by ZP generators and the migration tool.

Only recognize complete, single-line calls. Never reorder derivations or
substitute strings under binders. Unrecognized source is passed through.
"""
from collections import Counter
from pathlib import Path
import re

CALL = re.compile(r'(\w+) = (\w+)\(([^,#\n]+(?:, [^,#\n]+)*)\)')
REF = re.compile(r'@(\w+)')
TERM = re.compile(r'term (\w+) = (.+)')


def step(name, rule, *args):
    return f"{name} = {rule}({', '.join(args)})"


class Script:
    """Flat source writer for generators that already track their own formulas."""
    def __init__(self, theory='zf', *, header=()):
        if theory not in ('pa', 'zf', 'zfc'):
            raise ValueError(theory)
        self.theory = theory
        self.lines = [*header, 'theory ' + theory]

    def step(self, rule, *args, name=None):
        name = name or f's{len(self.lines)}'
        self.lines.append(step(name, rule, *args))
        return '@' + name

    def use(self, h, *args):
        return self.step('specialize', h, *args) if args else h

    def rename_last(self, ref, name):
        if not self.lines[-1].startswith(ref[1:] + ' = '):
            raise ValueError('can only name the last step')
        self.lines[-1] = name + self.lines[-1][len(ref) - 1:]
        return '@' + name


def client(theory, path, params, exports, *, style='named'):
    """Exercise each export; catalog clients additionally match every exact goal."""
    bindings = ', '.join(f'{x} := {x}' for x in params)
    suffix = f' ({bindings})' if bindings else ''
    lines = [f'theory {theory}', f'import lib = "{path}"{suffix}']
    if style == 'direct':
        # Re-elaborating a quantified predicate in a term declaration can choose
        # a different eta form. Reuse the imported proposition without restating it.
        lines.append('refl = ax_eq_refl(False)')
        for name, goal in exports:
            lines.extend([f'weak_{name} = weaken(@lib::{name}, (False False =))',
                          f'use_{name} = mp(@refl, @weak_{name})'])
        return lines + [f'check {goal}']
    numbered = style == 'numbered'
    for i, (name, goal) in enumerate(exports):
        tag = str(i) if numbered else '_' + name
        term = 'Goal' + tag if numbered else name
        lines.extend([f'term {term} = {goal}', f'h{tag} = assume(${term})',
                      f'id{tag} = deduct_hyp(@h{tag}, @h{tag})',
                      f'use{tag} = mp(@lib::{name}, @id{tag})'])
    return lines + [f'check ${term}']


def compact(lines, protected=()):
    uses = Counter(REF.findall('\n'.join(lines)))
    keep = set(protected)
    calls = {}
    for i, line in enumerate(lines):
        m = CALL.fullmatch(line)
        if m:
            name, rule, args = m.groups()
            calls[i] = name, rule, args.split(', ')
    out = list(lines)

    def single(name, count=1):
        return name not in keep and uses[name] == count

    # Pair both ends before hiding a folded hypothesis. A witness may have
    # multiple uses of its unfolded proof, but only one discharge here.
    opens = {}
    for i, (name, rule, args) in calls.items():
        if i + 1 not in calls:
            continue
        dest, nxt, rest = calls[i + 1]
        if (rule == 'assume_exists' and nxt == 'unfold_exists' and len(args) == 2
                and rest == ['@' + name, *args] and single(name, 2)
                and re.fullmatch(r'\w+', args[1])):
            opens['@' + name] = i, dest, args
        if (rule == 'deduct_hyp' and nxt == 'ex_elim_infer' and len(args) == 2
                and args[1] in opens and single(name) and len(rest) == 4):
            start, body, (ex, var) = opens[args[1]]
            if rest[0] == var and rest[2:] == [ex, '@' + name]:
                out[start] = out[i] = None
                out[start + 1] = step(body, 'witness', ex, var)
                out[i + 1] = step(dest, 'finish_witness', ex, var, args[0])

    previous = None
    for i, (name, rule, args) in calls.items():
        if rule not in ('mp', 'inst', 'specialize') or len(args) < 2:
            previous = None
            continue
        if rule == 'mp':
            args = args[::-1]
        if previous and previous[0] + 1 == i and args[0] == '@' + previous[1] and single(previous[1]):
            out[i - 1] = None
            args = previous[2] + args[1:]
            out[i] = step(name, 'specialize', *args)
        previous = i, name, args
    return [line for line in out if line is not None]


def emit(path: Path, lines):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text('\n'.join(compact(lines)) + '\n', encoding='utf-8')
