"""Refresh old catalog metadata only for version-only workspace releases.

Never substitutes for replay of new/modified proofs. Refuse changes beyond the
workspace package version, including rule, dependency and checker changes.
"""
import hashlib
import json
import re
import subprocess

from build_pa_catalog import ROOT, dependency_hashes, sha256, toolchain


def committed(path):
    return subprocess.check_output(['git', 'show', f'HEAD:{path}'], cwd=ROOT)


def main():
    current = toolchain()
    old_hashes = current['checker_source_sha256'].copy()
    version = rb'(?m)^version = "([0-9]+\.[0-9]+\.[0-9]+)"$'
    previous = re.search(version, committed('Cargo.toml'))[1]
    release = re.search(version, (ROOT / 'Cargo.toml').read_bytes())[1]
    rules = subprocess.check_output(['cargo', 'run', '-q', '--', 'rules'], cwd=ROOT)
    old_rules = rules.replace(b'ZetaProver ' + release, b'ZetaProver ' + previous, 1)
    for filename in ('Cargo.toml', 'Cargo.lock'):
        old = committed(filename)
        new = (ROOT / filename).read_bytes()
        if old.replace(b'version = "' + previous + b'"', b'version = "' + release + b'"') != new:
            raise SystemExit(f'{filename}: not a version-only change')
        old_hashes[filename] = hashlib.sha256(old).hexdigest()
    updates = {}
    for path in (ROOT / 'library').rglob('catalog.json'):
        data = json.loads(path.read_text())
        if data['toolchain'] == current:
            continue
        if (path.read_bytes() != committed(path.relative_to(ROOT)) or
                data['toolchain'] != dict(current, checker_source_sha256=old_hashes,
                                          rules_sha256=hashlib.sha256(old_rules).hexdigest())):
            raise SystemExit(f'{path}: changed catalog or toolchain; rebuild instead')
        for item in data['entries']:
            source = ROOT / item['source']
            evidence = item['verification']
            if dependency_hashes(source) != evidence['dependency_sha256']:
                raise SystemExit(f'{source}: proof changed; rebuild instead')
            if 'client_sha256' in evidence and sha256(ROOT / item['clients'][0]) != evidence['client_sha256']:
                raise SystemExit(f'{source}: client changed; rebuild instead')
        data['toolchain'] = current
        updates[path] = json.dumps(data, indent=2, ensure_ascii=False) + '\n'
    for path, content in updates.items():
        path.write_text(content)
        print(f'updated version metadata: {path.relative_to(ROOT)}')


if __name__ == '__main__':
    main()
