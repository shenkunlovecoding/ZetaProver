"""Experimental ZP propositional subset -> local witnesses, not a checker."""
import re
import struct

RULES = ('assume', 'mp', 'deduct', 'ax_imp_1', 'ax_and_left', 'ax_and_right',
         'ax_and_intro', 'ax_iff_intro')


def pack(path):
    terms, aliases, names, steps = {}, {}, {}, []

    def intern(op, a=0, b=0):
        return terms.setdefault((op, a, b), len(terms))

    def imp(a, b):
        return intern(1, a, b)

    def formula(text):
        tokens = iter(re.findall(r'\$?[a-zA-Z_][a-zA-Z_0-9]*|\S', text))

        def parse():
            t = next(tokens)
            if t == '(':
                a, b = parse(), parse()
                op = ('→', '∧', '=').index(next(tokens)) + 1
                if next(tokens) != ')':
                    raise ValueError('expected )')
                return intern(op, a, b)
            if t.startswith('$'):
                return aliases[t[1:]]
            return intern(0, ('False', 'p', 'q', 'r').index(t))

        result = parse()
        if next(tokens, None) is not None:
            raise ValueError('extra term tokens')
        return result

    def ref(s):
        if not s.startswith('@'):
            raise ValueError('expected @step')
        return names[s[1:]]

    def emit(rule, a, b=0):
        mask = 0
        if rule == 'assume':
            out, mask = a, 1 << a
        elif rule == 'mp':
            # Guess the consequent; the verifier must check both premises.
            out = list(terms)[steps[b][3]][2]
            mask = steps[a][4] | steps[b][4]
        elif rule == 'deduct':
            out, mask = imp(b, steps[a][3]), steps[a][4] & ~(1 << b)
        elif rule == 'ax_imp_1':
            out = imp(a, imp(b, a))
        elif rule == 'ax_and_left':
            out = imp(intern(2, a, b), a)
        elif rule == 'ax_and_right':
            out = imp(intern(2, a, b), b)
        elif rule == 'ax_and_intro':
            out = imp(a, imp(b, intern(2, a, b)))
        elif rule == 'ax_iff_intro':
            out = imp(imp(a, b), imp(imp(b, a), intern(3, a, b)))
        else:
            raise ValueError(f'unsupported rule {rule}')
        steps.append((RULES.index(rule), a, b, out, mask))
        return len(steps) - 1

    goal = None
    for n, line in enumerate(path.read_text().splitlines(), 1):
        s = line.partition('#')[0].strip()
        if not s:
            continue
        try:
            if goal is not None:
                raise ValueError('check must be last')
            if s.startswith('check '):
                goal = formula(s[6:])
                continue
            lhs, rhs = map(str.strip, s.split('=', 1))
            if lhs.startswith('term '):
                key = lhs[5:].strip()
                if key in aliases or not key.isidentifier():
                    raise ValueError('bad alias')
                aliases[key] = formula(rhs)
                continue
            call = re.fullmatch(r'(\w+)\((.*)\)', rhs)
            if not call or not lhs.isidentifier() or lhs in names:
                raise ValueError('bad step')
            rule, args = call.groups()
            xs = [x.strip() for x in args.split(',')]
            if len(xs) != (1 if rule == 'assume' else 2):
                raise ValueError('arity')
            if rule == 'iff_intro':
                f, g = map(ref, xs)
                _, a, b = list(terms)[steps[f][3]]
                ax = emit('ax_iff_intro', a, b)
                names[lhs] = emit('mp', g, emit('mp', f, ax))
            else:
                parsers = {'mp': (ref, ref), 'deduct': (ref, formula)}
                names[lhs] = emit(rule, *(fn(x) for fn, x in zip(
                    parsers.get(rule, (formula, formula)), xs)))
        except (ValueError, KeyError, StopIteration) as e:
            raise ValueError(f'{path}:{n}: {s}: {e}') from e
    if goal is None or not steps or max(len(terms), len(steps)) > 256:
        raise ValueError('require 1..256 terms and steps, final check')
    if any((op == 0 and a >= 32) or (op == 2 and b >= 32)
           for op, a, b, _, _ in steps):
        raise ValueError('hypothesis term ID must fit a 32-bit set')
    header = struct.pack('<III', len(terms), len(steps), goal)
    return (header + b''.join(struct.pack('<4B', *t, 0) for t in terms)
            + b''.join(struct.pack('<4BI', *row) for row in steps))
