#!/usr/bin/env python3
"""Verify a selected PA proof catalog against the checker.

The Rust checker is the source of truth; this script replays catalogued sources
and compares exact RPN, step count, recursive import digests, closedness and the
primitive dependency footprint of each export.  Constructive entries must not
reach `ax_lem`, and the catalog's checker fingerprint must match the checked-out
toolchain.  Release metadata and source paths are checked against the selected
catalog scope.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

from pa_dag_footprint import footprint as dag_footprint, export_trace_step
from pa_catalog_scope import HEADER_FIELDS, ROOT, scope_for_catalog_path, scope_for_header

IMPORT_RE = re.compile(r'^\s*import\s+\w+\s*=\s*"([^"]+)"', re.MULTILINE)


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def dependency_hashes(source: Path) -> dict[str, str]:
    seen: set[Path] = set()
    pending = [source]
    while pending:
        current = pending.pop().resolve()
        if current in seen:
            continue
        seen.add(current)
        for raw in IMPORT_RE.findall(current.read_text()):
            child = (current.parent / raw).resolve()
            if child.is_file():
                pending.append(child)
    return {str(path.relative_to(ROOT)): sha256(path) for path in sorted(seen)}


def checker_fingerprint() -> dict:
    rules = subprocess.run(["cargo", "run", "-q", "--", "rules"], cwd=ROOT,
                           capture_output=True, check=False)
    if rules.returncode:
        raise SystemExit("`zetaprover rules` failed")
    sources = sorted([
        *ROOT.glob("crates/zeta-core/src/*.rs"),
        *ROOT.glob("crates/zeta-syntax/src/*.rs"),
        *ROOT.glob("crates/zeta-cli/src/*.rs"),
        *ROOT.glob("crates/*/Cargo.toml"),
        ROOT / "Cargo.lock",
        ROOT / "Cargo.toml",
    ])
    return {
        "rules_sha256": hashlib.sha256(rules.stdout).hexdigest(),
        "checker_source_sha256": {str(path.relative_to(ROOT)): sha256(path)
                                  for path in sources},
    }


def replay(source: Path) -> dict:
    result = subprocess.run(
        ["cargo", "run", "-q", "--", "check", str(source.relative_to(ROOT)), "--json"],
        cwd=ROOT, text=True, capture_output=True, check=False,
    )
    try:
        return json.loads(result.stdout)
    except json.JSONDecodeError:
        return {"ok": False, "error": result.stderr.strip() or result.stdout.strip()}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalog", nargs="?", default="library/catalog.json",
                        help="catalog path (default: library/catalog.json)")
    args = parser.parse_args()
    requested_path = Path(args.catalog)
    catalog_path = (requested_path if requested_path.is_absolute()
                    else ROOT / requested_path).resolve()
    try:
        catalog = json.loads(catalog_path.read_text())
    except (OSError, json.JSONDecodeError) as err:
        print(f"cannot read catalog {catalog_path}: {err}", file=sys.stderr)
        return 2

    scope = (scope_for_catalog_path(catalog_path)
             or scope_for_header(catalog))
    if scope is None:
        print("FAIL: catalog release/status/scope do not identify a supported source root")
        return 2
    failures = 0
    for field in HEADER_FIELDS:
        if catalog.get(field) != scope.release[field]:
            print(f"FAIL: catalog {field} is {catalog.get(field)!r}; "
                  f"expected {scope.release[field]!r} for {scope.name}")
            failures += 1

    entries = catalog.get("entries", [])
    if not entries:
        print("catalog has no entries", file=sys.stderr)
        return 2
    if catalog.get("toolchain") != checker_fingerprint():
        print("FAIL: checker/toolchain fingerprint mismatch")
        failures += 1
    seen: set[str] = set()
    by_source: dict[str, list[dict]] = {}
    for entry in entries:
        ident, source, step = entry.get("id"), entry.get("source"), entry.get("step")
        verified = entry.get("verification", {})
        if (not isinstance(ident, str) or not ident or ident in seen
                or not isinstance(source, str) or not isinstance(step, str)
                or not isinstance(entry.get("expected_rpn"), str)
                or not isinstance(entry.get("classical"), bool)
                or not isinstance(verified.get("steps"), int)
                or verified["steps"] < 1
                or "exact_dag" not in verified):
            print(f"FAIL {ident!r}: invalid, duplicate, or non-verifiable metadata")
            failures += 1
            continue
        seen.add(ident)
        by_source.setdefault(source, []).append(entry)

    for source, group in by_source.items():
        path = (ROOT / source).resolve()
        if not scope.includes_source(path):
            root = scope.source_root.relative_to(ROOT).as_posix()
            print(f"FAIL {source}: source is outside {scope.name} root {root}")
            failures += len(group)
            continue
        report = replay(path) if path.is_file() else {"ok": False, "error": "missing source"}
        for entry in group:
            ident = entry["id"]
            verified = entry["verification"]
            digest = sha256(path) if path.is_file() else None
            deps = dependency_hashes(path) if path.is_file() else {}
            if (not path.is_file() or digest != verified.get("input_sha256")
                    or verified.get("dependency_sha256") != deps):
                print(f"FAIL {ident}: source/dependency digest mismatch")
                failures += 1
                continue
            if not report.get("ok") or report.get("step_count") != verified["steps"]:
                print(f"FAIL {ident}: replay failed or step count changed: "
                      f"{report.get('error', report.get('step_count'))}")
                failures += 1
                continue
            try:
                count, axioms = dag_footprint(report, entry["step"])
                exported = export_trace_step(report, entry["step"])
            except (ValueError, TypeError) as err:
                print(f"FAIL {ident}: exact DAG audit: {err}")
                failures += 1
                continue
            exact = {"version": 1, "dependency_nodes": count, "axiom_footprint": axioms}
            if verified["exact_dag"] != exact:
                print(f"FAIL {ident}: exact DAG footprint mismatch")
                failures += 1
                continue
            if entry["classical"] != ("ax_lem" in axioms):
                print(f"FAIL {ident}: classical flag disagrees with axiom footprint")
                failures += 1
                continue
            if exported.get("prop") != entry["expected_rpn"] or exported.get("hypotheses") != []:
                print(f"FAIL {ident}: expected closed {entry['expected_rpn']!r}, "
                      f"got {exported.get('prop')!r}")
                failures += 1
            else:
                print(f"OK   {ident}: {report['step_count']} steps, {count} DAG nodes")
    if failures:
        print(f"{failures} catalog entr{'y' if failures == 1 else 'ies'} failed")
        return 1
    print(f"verified {len(entries)} catalog entries from {len(by_source)} sources")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
