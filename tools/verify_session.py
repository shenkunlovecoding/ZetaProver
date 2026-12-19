#!/usr/bin/env python3
"""Replay once, optionally with --gvn. --all-modes cross-checks batch against the standalone checker.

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
from concurrent.futures import ThreadPoolExecutor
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
        raise SystemExit(f"session failed (exit {out.returncode}, first root: {files[0]})\n{out.stderr or out.stdout[-1000:]}")
    table = {}
    for line in out.stdout.splitlines():
        parts = line.split("\t")
        if len(parts) == 1 and line.startswith(('batch:', '  gvn:')):
            continue
        if len(parts) != 3 or not parts[1].isdigit() or not parts[2].strip() or parts[0] in table:
            raise SystemExit(f'invalid or duplicate batch row: {line[:200]}')
        table[parts[0]] = (int(parts[1]), parts[2].strip())
    expected = {str(p.relative_to(ROOT)) for p in files}
    if table.keys() != expected:
        raise SystemExit(f'incomplete or unexpected batch output: {sorted(expected ^ table.keys())[:5]}')
    return table


def replay(gvn: bool, files: list[Path], jobs: int) -> dict[str, tuple[int, str]]:
    if jobs == 1:
        return session(gvn, files)
    # Spread adjacent, often similarly expensive, roots across batches. Queue
    # several batches per worker so one heavy import graph doesn't stall a CPU.
    count = min(len(files), 4 * jobs)
    groups = [files[i::count] for i in range(count)]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tables = pool.map(lambda group: session(gvn, group), groups)
        merged = {name: result for table in tables for name, result in table.items()}
    return {str(p.relative_to(ROOT)): merged[str(p.relative_to(ROOT))] for p in files}


def check_pair(path: Path) -> tuple[tuple[int, str], tuple[int, str]]:
    return check(path, False), check(path, True)


def main() -> int:
    parser = argparse.ArgumentParser(description='Single batch replay by default; --all-modes for session/GVN regressions.')
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--gvn', action='store_true', help='run only the GVN-enabled batch')
    modes.add_argument('--all-modes', action='store_true', help='compare plain and GVN results in batch and standalone checks')
    parser.add_argument('-j', '--jobs', type=int, default=1, help='maximum concurrent checker processes (default: 1)')
    parser.add_argument('paths', nargs='*', type=Path)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    for path in args.paths:
        if not path.exists() or not path.resolve().is_relative_to(ROOT):
            parser.error(f'expected an existing path inside the repository: {path}')
    files = sorted({p.resolve() for root in args.paths for p in
                    (root.rglob('*.zp') if root.is_dir() else [root])}) if args.paths else scripts()
    if not files:
        parser.error('no scripts found')
    subprocess.run(['cargo', 'build', '-q', '--release'], cwd=ROOT, check=True)
    jobs = min(args.jobs, len(files))
    batch = replay(args.gvn, files, jobs)
    if not args.all_modes:
        mode = 'single batch' if jobs == 1 else f'parallel batches, jobs={jobs}'
        if args.gvn:
            mode += ', GVN'
        print(f'verified {len(files)} scripts ({mode})')
        return 0
    gvn_session = replay(True, files, jobs)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        standalone = list(pool.map(check_pair, files))
    mismatches = 0
    for path, (plain, numbered) in zip(files, standalone):
        rel = str(path.relative_to(ROOT))
        steps, rpn = plain
        for label, got in (
            ("check --gvn", numbered),
            ("session", batch.get(rel)),
            ("session --gvn", gvn_session.get(rel)),
        ):
            if got != (steps, rpn):
                mismatches += 1
                print(f"MISMATCH {rel} [{label}]\n  check: {steps} {rpn}\n  got:   {got}")
    print(f"verified {len(files)} scripts x 4 modes (check, check --gvn, session, session --gvn), {mismatches} mismatches")
    return 1 if mismatches else 0


if __name__ == "__main__":
    raise SystemExit(main())
