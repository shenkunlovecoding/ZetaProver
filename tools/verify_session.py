#!/usr/bin/env python3
"""Cross-checks the session (`batch`) against the one-process checker.

Three things have to agree for every script in the repository:

1. `check` and `check --gvn` prove the same theorem with the same trace size;
2. a long-lived session (`batch --dump`) proves exactly what `check` proves;
3. the session's GVN run proves exactly what the session's plain run proves.

If any of them disagrees the script prints the mismatch and exits non-zero.
That is the property that makes sharing an import across scripts legitimate:
reusing a replay must not change a single term.
"""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / "target" / "release" / "zetaprover"
STEP_RE = re.compile(r"steps? in")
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


def session(gvn: bool) -> dict[str, tuple[int, str]]:
    args = [str(BIN), "batch", "--dump"] + (["--gvn"] if gvn else []) + [str(p.relative_to(ROOT)) for p in scripts()]
    out = subprocess.run(args, cwd=ROOT, capture_output=True, text=True)
    if out.returncode:
        raise SystemExit(f"session failed\n{out.stdout}\n{out.stderr}")
    table = {}
    for line in out.stdout.splitlines():
        parts = line.split("\t")
        if len(parts) != 3:
            continue
        table[parts[0]] = (int(parts[1]), parts[2].strip())
    return table


def main() -> int:
    files = scripts()
    plain_session = session(False)
    gvn_session = session(True)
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
