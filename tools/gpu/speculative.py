#!/usr/bin/env python3
"""Build a private candidate emitter. Never link its crates into the real CLI."""
from __future__ import annotations
import hashlib
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "target/gpu"


def _replace(text, anchor, replacement, count=1):
    if text.count(anchor) != count:
        raise RuntimeError(f'private producer source drift: {anchor!r}')
    return text.replace(anchor, replacement)


def _omit(text, start, stop):
    if text.count(start) != 1:
        raise RuntimeError(f'private producer source drift: {start!r}')
    lo = text.index(start)
    hi = text.index(stop, lo)
    if '\n    }\n' in text[lo:hi]:
        raise RuntimeError('refusing to cross a function boundary')
    return text[:lo] + text[hi:]


def candidate_kernel(text):
    # Keep construction, ownership, target elaboration and the set-mode gate.
    # Defer theorem sort witnesses and logical side conditions to the GPU.
    text = _replace(text, '''        if let Err(err) = self.check_sorted_prop(prop) {
            return Err(self.ill_sorted(prop, err));
        }
''', '', 2)
    text = _replace(text, '        let hyps = self.intern_hyps(vec![prop]);',
                    '        let _ = self.check_sorted_prop(prop); // bracket hints only\n'
                    '        let hyps = self.intern_hyps(vec![prop]);')
    text = _replace(text, '        let prop = self.imp(self.consts.falsity, p);',
                    '        let _ = self.check_sorted_prop(p); // exfalso may introduce a predicate\n'
                    '        let prop = self.imp(self.consts.falsity, p);')
    text = _omit(text, '        let domain = self.domain_sort();\n        let result = self.sort_transaction',
                 '        self.gvn_mark_gate(prop);')
    text = _replace(text, '        param: TermId,\n    ) -> Result<Thm, Error> {\n        self.gvn_mark_gate(prop);',
                    '        _param: TermId,\n    ) -> Result<Thm, Error> {')
    text = _omit(text, '        if args[0] != antecedent.prop {',
                 '        let hyps = self.union_hyps(antecedent.hyps, implication.hyps);')
    text = _omit(text, '        if !hypotheses.contains(&hypothesis) {', '        let remaining = hypotheses')
    text = _omit(text, '        self.ensure_absent_from_term("forall_intro",', '        let prop = self.forall(pred);')
    text = _omit(text, '        self.ensure_absent_from_term("ex_elim", atom, pred,', '        self.make_with_domain(conclusion,')
    return text


def build() -> Path:
    """Return a private speculative exporter binary; original Rust is untouched."""
    OUT.mkdir(parents=True, exist_ok=True)
    files = {'Cargo.toml': _replace((ROOT/'Cargo.toml').read_text(),
                                   '"crates/zeta-cli"', '"tools/gpu/export"')}
    for crate in ('crates/zeta-core', 'crates/zeta-syntax', 'tools/gpu/export'):
        base = ROOT / crate
        for file in [base/'Cargo.toml', *sorted((base/'src').rglob('*.rs'))]:
            files[str(file.relative_to(ROOT))] = file.read_text()
    tags = 'tools/gpu/export/tags.h'
    files[tags] = (ROOT/tags).read_text()
    manifest = 'tools/gpu/export/Cargo.toml'
    files[manifest] = _replace(_replace(files[manifest], '[workspace]\n', ''),
                               '"zp-gpu-export"', '"zp-candidate"')
    kernel = 'crates/zeta-core/src/kernel.rs'
    files[kernel] = candidate_kernel(files[kernel])
    key = hashlib.sha256()
    for name, content in files.items():
        key.update((name+'\0'+content+'\0').encode())
    binary = OUT / ('zp-candidate-'+key.hexdigest())
    if not binary.exists():
        with tempfile.TemporaryDirectory(dir=OUT) as tmp:
            work = Path(tmp)
            for name, content in files.items():
                dst = work / name
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_text(content)
            subprocess.run(['cargo', 'build', '-q', '--release', '-p', 'zp-candidate',
                            '--target-dir', work/'target'], cwd=work, check=True)
            (work/'target/release/zp-candidate').replace(binary)
    return binary
