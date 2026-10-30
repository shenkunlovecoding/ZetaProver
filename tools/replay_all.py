#!/usr/bin/env python3
"""Replay every proof script in the repository with the release checker.

Covers `library/`, `examples/` and nested example directories.  Exits non-zero
on the first failing script, so it is the one command that validates the whole
checked corpus.
"""
from __future__ import annotations

import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def main() -> int:
    build = subprocess.run(["cargo", "build", "-q", "--release"], cwd=ROOT)
    if build.returncode:
        return build.returncode
    binary = ROOT / "target/release/zetaprover"
    files = sorted({*ROOT.glob("library/**/*.zp"), *ROOT.glob("examples/**/*.zp")})
    started = time.monotonic()
    failures = 0
    for path in files:
        result = subprocess.run([str(binary), "check", str(path.relative_to(ROOT))],
                                cwd=ROOT, capture_output=True, text=True)
        if result.returncode:
            failures += 1
            print(f"FAIL {path.relative_to(ROOT)}\n{result.stdout}{result.stderr}")
    elapsed = time.monotonic() - started
    print(f"replayed {len(files)} scripts, {failures} failed, {elapsed:.1f}s")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
