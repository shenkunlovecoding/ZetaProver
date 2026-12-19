#!/usr/bin/env python3
"""Plan a ZP migration, or validate it in isolation before --write."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import shutil
import tempfile

from verify_session import ROOT, session
from zp_proof import compact, TERM
import subprocess


def definitions(path):
    return dict(m.groups() for line in path.read_text().splitlines() if (m := TERM.fullmatch(line)))


def rewrite(path, source, protected):
    lines = compact(source.splitlines(), protected)
    # These four closed definitions have no module parameters. Identical text
    # alone is not sufficient for sharing arbitrary open definitions.
    if path == ROOT / 'library/set/cantor.zp' and 'import rel = "relation.zp"' in lines:
        shared = definitions(path.with_name('relation.zp'))
        for i, line in enumerate(lines):
            m = TERM.fullmatch(line)
            if m and m[1] in {'Function', 'Surjection', 'Rel', 'PairIn'} and shared.get(m[1]) == m[2]:
                lines[i] = f'term {m[1]} = $rel::{m[1]}'
    return '\n'.join(lines) + ('\n' if source.endswith('\n') else '')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='check, then apply to the working tree')
    parser.add_argument('paths', nargs='*', type=Path, help='cataloged library modules or directories (default: set + foundation)')
    args = parser.parse_args()
    scopes = args.paths or [ROOT / 'library/set', ROOT / 'library/foundation']
    paths = {p.resolve() for scope in scopes for p in (scope.rglob('*.zp') if scope.is_dir() else [scope])}
    entries = defaultdict(list)
    for catalog in (ROOT / 'library').rglob('catalog.json'):
        for item in json.loads(catalog.read_text())['entries']:
            entries[ROOT / item['source']].append(item)
    if not paths or paths - entries.keys():
        parser.error('select cataloged library modules only')
    protected = {x['step'] for items in entries.values() for x in items}
    for folder in ('examples', 'library'):
        for file in (ROOT / folder).rglob('*.zp'):
            protected.update(re.findall(r'@(?:\w+::)+(\w+)', file.read_text()))
    changes = {}
    originals = {}
    expected = {}
    for path in sorted(paths):
        old = path.read_text()
        new = rewrite(path, old, protected)
        if new == old:
            continue
        last = re.findall(r'^(\w+)\s*=', old, re.M)[-1]
        final = next((e for e in entries[path] if e['step'] == last), None)
        if not final:
            parser.error(f'{path}: no cataloged final step')
        rel = path.relative_to(ROOT)
        originals[rel], changes[rel] = old, new
        expected[rel] = final['verification']['steps'], final['expected_rpn']
        print(f'{rel}: {len(old.splitlines())} -> {len(new.splitlines())}')
    print(f'{len(changes)} modules; saved {sum(originals[p].count(chr(10))-s.count(chr(10)) for p,s in changes.items())} lines')
    if not args.write or not changes:
        return
    subprocess.run(['cargo', 'build', '-q', '--release'], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory(dir=ROOT / 'target') as tmp:
        stage = Path(tmp)
        shutil.copytree(ROOT / 'library', stage / 'library', ignore=shutil.ignore_patterns('*.json'))
        for rel, text in changes.items():
            (stage / rel).write_text(text)
        table = session(False, [stage / rel for rel in changes])
        for rel, baseline in expected.items():
            if table.get(str((stage / rel).relative_to(ROOT))) != baseline:
                raise SystemExit(f'{rel}: changed step count or final RPN; no files written')
    if any((ROOT / p).read_text() != text for p, text in originals.items()):
        raise SystemExit('concurrent changes; refusing to overwrite')
    for rel, text in changes.items():
        (ROOT / rel).write_text(text)
    print('Applied. Regenerate the affected catalogs before committing.')


if __name__ == '__main__':
    main()
