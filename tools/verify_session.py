#!/usr/bin/env python3
"""Replay once. --all-modes cross-checks batch against the standalone checker.

Three things have to agree for every script in the repository:

1. `check` and `check --gvn` prove the same theorem with the same trace size;
2. a long-lived session (`batch --dump`) proves exactly what `check` proves;
3. the session's GVN run proves exactly what the session's plain run proves.

If any of them disagrees the script prints the mismatch and exits non-zero.
That is the property that makes sharing an import across scripts legitimate:
reusing a replay must not change a single term.
"""
from __future__ import annotations

import argparse
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / "target" / "release" / "zetaprover"
SUMMARY_RE = re.compile(r": (\d+) steps? in")
RPN_RE = re.compile(r"rpn: (.+)")


def scripts() -> list[Path]:
    return sorted({*ROOT.glob("library/**/*.zp"), *ROOT.glob("examples/**/*.zp")})


def check(path: Path, gvn: bool) -> tuple[int, str]:
    args = [str(BIN), "check", str(path.relative_to(ROOT))]
    if gvn:
        args.append("--gvn")
    out = subprocess.run(args, cwd=ROOT, capture_output=True, text=True)
    if out.returncode:
        raise SystemExit(f"FAIL {path}\n{out.stderr}")
    return int(SUMMARY_RE.search(out.stdout).group(1)), RPN_RE.search(out.stdout).group(1).strip()


def session(gvn: bool, files: list[Path]) -> dict[str, tuple[int, str]]:
    args = [str(BIN), "batch", "--dump"] + (["--gvn"] if gvn else []) + [str(p.relative_to(ROOT)) for p in files]
    out = subprocess.run(args, cwd=ROOT, capture_output=True, text=True)
    if out.returncode:
        raise SystemExit(f"session failed\n{out.stderr or out.stdout[-1000:]}")
    table = {}
    for line in out.stdout.splitlines():
        parts = line.split("\t")
        if len(parts) != 3:
            continue
        table[parts[0]] = (int(parts[1]), parts[2].strip())
    return table


def main() -> int:
    parser = argparse.ArgumentParser(description='Single batch replay by default; --all-modes for session/GVN regressions.')
    parser.add_argument('--all-modes', action='store_true')
    parser.add_argument('paths', nargs='*', type=Path)
    args = parser.parse_args()
    for path in args.paths:
        if not path.exists() or not path.resolve().is_relative_to(ROOT):
            parser.error(f'expected an existing path inside the repository: {path}')
    files = sorted({p.resolve() for root in args.paths for p in
                    (root.rglob('*.zp') if root.is_dir() else [root])}) if args.paths else scripts()
    if not files:
        parser.error('no scripts found')
    subprocess.run(['cargo', 'build', '-q', '--release'], cwd=ROOT, check=True)
    plain_session = session(False, files)
    if set(plain_session) != {str(p.relative_to(ROOT)) for p in files}:
        raise SystemExit('incomplete batch output')
    if not args.all_modes:
        print(f'verified {len(files)} scripts (single batch)')
        return 0
    gvn_session = session(True, files)
    mismatches = 0
    for path in files:
        rel = str(path.relative_to(ROOT))
        steps, rpn = check(path, False)
        steps_gvn, rpn_gvn = check(path, True)
        for label, got in (
            ("check --gvn", (steps_gvn, rpn_gvn)),
            ("session", plain_session.get(rel)),
            ("session --gvn", gvn_session.get(rel)),
        ):
            if got != (steps, rpn):
                mismatches += 1
                print(f"MISMATCH {rel} [{label}]\n  check: {steps} {rpn}\n  got:   {got}")
    print(f"verified {len(files)} scripts x 4 modes (check, check --gvn, session, session --gvn), {mismatches} mismatches")
    return 1 if mismatches else 0


if __name__ == "__main__":
    raise SystemExit(main())
