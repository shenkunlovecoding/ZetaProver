#!/usr/bin/env python3
"""Benchmark `--gvn` against the plain checker and cross-check the result.

For every script in `library/` and `examples/` this runs the checker with and
without GVN, three times each, and asserts that both produce the same step count
and the same conclusion.  That equality is the correctness statement: GVN may
reuse a derivation, never change one.

`tools/verify_session.py` is the stronger check: it also compares a long-lived
session against one process per script.
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BIN = ROOT / "target" / "release" / "zetaprover"
STEP_RE = re.compile(r"steps? in ([\d.]+)(µs|ms|s)")
UNIT = {"µs": 1e-3, "ms": 1.0, "s": 1e3}
GVN_RE = re.compile(r"gvn: (\d+) of (\d+) derivations reused")


def run(script, gvn):
    args = [str(BIN), "check", str(script)] + (["--gvn"] if gvn else [])
    out = subprocess.run(args, capture_output=True, text=True)
    if out.returncode != 0:
        raise SystemExit(f"FAILED {script} {'--gvn' if gvn else ''}\n{out.stderr}")
    text = out.stdout
    steps = int(re.search(r": (\d+) steps? in", text).group(1))
    ms = float(STEP_RE.search(text).group(1)) * UNIT[STEP_RE.search(text).group(2)]
    rpn = re.search(r"rpn: (.+)", text).group(1).strip()
    stats = GVN_RE.search(text)
    hits = int(stats.group(1)) if stats else 0
    lookups = int(stats.group(2)) if stats else 0
    return steps, ms, rpn, hits, lookups


def main():
    scripts = sorted(list((ROOT / "library").rglob("*.zp"))
                     + list((ROOT / "examples").rglob("*.zp")))
    if len(sys.argv) > 1:
        scripts = [p for p in scripts if sys.argv[1] in str(p)]
    base_total = gvn_total = 0.0
    hits = lookups = 0
    worst = []
    for script in scripts:
        best_base = best_gvn = 1e9
        for _ in range(3):
            steps_b, ms_b, rpn_b, _, _ = run(script, False)
            best_base = min(best_base, ms_b)
            steps_g, ms_g, rpn_g, h, l = run(script, True)
            best_gvn = min(best_gvn, ms_g)
        if steps_b != steps_g or rpn_b != rpn_g:
            raise SystemExit(f"MISMATCH {script}\n  base {steps_b} {rpn_b}\n  gvn  {steps_g} {rpn_g}")
        base_total += best_base
        gvn_total += best_gvn
        hits += h
        lookups += l
        worst.append((best_base - best_gvn, script.relative_to(ROOT), best_base, best_gvn))
    print(f"scripts          {len(scripts)}")
    print(f"plain            {base_total:9.1f} ms")
    print(f"gvn              {gvn_total:9.1f} ms   speedup {base_total/gvn_total:.2f}x")
    print(f"derivations      {hits} of {lookups} reused ({100*hits/max(lookups,1):.1f}%)")
    print("\ntop savings (ms, plain -> gvn)")
    for delta, name, b, g in sorted(worst, reverse=True)[:10]:
        print(f"  {str(name):44} {b:8.1f} -> {g:8.1f}  ({b/g:.2f}x)")


if __name__ == "__main__":
    main()
