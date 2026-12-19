"""Search checked catalogs by canonical postfix tree patterns. No proof authority."""
import argparse
import json
from pathlib import Path
import re

LIB = Path(__file__).resolve().parents[1] / 'library'
CATALOGS = ('catalog.json', 'nat/number_theory/catalog.json', 'set/catalog.json',
            'foundation/catalog.json')


def parse(text):
    stack = [[]]
    for token in re.findall(r'\(|\)|[^()\s]+', text):
        if token == '(':
            stack.append([])
        elif token == ')':
            if len(stack) == 1 or not stack[-1]:
                raise ValueError(f'unbalanced or empty group: {text}')
            stack[-2].append(tuple(stack.pop()))
        else:
            stack[-1].append(token)
    if len(stack) != 1 or len(stack[0]) != 1:
        raise ValueError(f'expected one RPN tree: {text}')
    return stack[0][0]


def render(tree):
    return tree if isinstance(tree, str) else '(' + ' '.join(map(render, tree)) + ')'


def match(pattern, tree, env):
    if isinstance(pattern, str):
        if pattern.startswith('?'):
            return pattern == '?' or env.setdefault(pattern, tree) == tree
        return pattern == tree
    return (isinstance(tree, tuple) and len(pattern) == len(tree)
            and all(match(p, t, env) for p, t in zip(pattern, tree)))


def split(tree):
    premises = []
    while isinstance(tree, tuple) and len(tree) == 3 and tree[2] == '→':
        premises.append(tree[0])
        tree = tree[1]
    return premises, tree


def instantiate(tree, env):
    if isinstance(tree, str):
        return env.get(tree, tree)
    return tuple(instantiate(child, env) for child in tree)


def search(entries, theory=None, name='', conclusion=None, premises=(), statement=None,
           parameters=()):
    for entry in entries:
        origin = entry.get('theory', 'pa')
        if theory and origin != theory and (theory, origin) != ('zfc', 'zf'):
            continue
        if name.casefold() not in entry['id'].casefold():
            continue
        tree = parse(entry['expected_rpn'])
        required, result = split(tree)
        env = {}

        def accepts(query, candidate):
            if not parameters:
                return match(query, candidate, env)
            # Reverse direction: only explicitly named schema parameters vary.
            pattern = instantiate(candidate, {p: '?' + p for p in parameters})
            return match(pattern, query, env)

        if statement and not accepts(statement, tree):
            continue
        if conclusion and not accepts(conclusion, result):
            continue
        if len(premises) > len(required) or not all(
                accepts(p, t) for p, t in zip(premises, required)):
            continue
        bindings = {k[1:]: v for k, v in env.items()} if parameters else {}
        remaining = [instantiate(p, bindings) for p in required[len(premises):]]
        yield dict(id=entry['id'], source=entry['source'], step=entry['step'],
                   theory=origin, classical=entry['classical'],
                   substitution={k: render(v) for k, v in env.items()},
                   remaining_premises=list(map(render, remaining)),
                   conclusion=render(instantiate(result, bindings)), proposition=entry['proposition'])


def catalogs():
    for path in CATALOGS:
        file = LIB / path
        if path == 'foundation/catalog.json' and not file.exists():
            continue
        yield from json.loads(file.read_text())['entries']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--theory', choices=['pa', 'zf', 'zfc'])
    parser.add_argument('--name', default='')
    parser.add_argument('--parameters', nargs='+', default=[],
                        help='reverse matching: bind these library parameters to query terms')
    parser.add_argument('--statement', type=parse)
    parser.add_argument('--conclusion', type=parse)
    parser.add_argument('--premise', dest='premises', type=parse, action='append', default=[],
                        help='ordered implication prefix; ?name captures one subtree, ? ignores it')
    print(json.dumps(list(search(catalogs(), **vars(parser.parse_args()))), ensure_ascii=False, indent=2))


if __name__ == '__main__':
    main()
