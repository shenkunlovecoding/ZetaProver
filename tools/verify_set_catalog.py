#!/usr/bin/env python3
"""Verify the independent ZF/ZFC set-library catalog against the checker.

Checks release metadata, toolchain fingerprint, every closed export's canonical
RPN, theory, conservative primitive axiom footprint, exact DAG footprint,
source/dependency digests, independent client closure, module/export coverage
of all `library/set/*.zp` files, and the fixed-axiom positive/negative evidence.
The PA catalogs are out of scope and untouched.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

from build_pa_catalog import dependency_hashes, imports_of, sha256, toolchain
from build_set_catalog import (
    CATALOG_PATH,
    FIXED_AXIOMS,
    PUBLIC_EXPORTS,
    RELEASE,
    ROOT,
    SET_ROOT,
    TERM_RE,
    example_clients,
    has_export,
    terms_of,
)
from pa_dag_footprint import export_trace_step, footprint as dag_footprint


def replay(source: Path) -> dict:
    import subprocess
    result = subprocess.run(
        ["cargo", "run", "-q", "--", "check", str(source.relative_to(ROOT)), "--json"],
        cwd=ROOT, text=True, capture_output=True, check=False,
    )
    try:
        return json.loads(result.stdout)
    except json.JSONDecodeError:
        return {"ok": False, "error": result.stderr.strip() or result.stdout.strip()}


def check_evidence(failures: list[str]) -> None:
    for axiom in FIXED_AXIOMS:
        for positive in axiom["positive"]:
            if not (ROOT / positive).is_file():
                failures.append(f"missing positive evidence {positive}")
        for negative in axiom["negative"]:
            path = ROOT / negative["file"]
            if not path.is_file():
                failures.append(f"missing negative evidence file {negative['file']}")
            elif f"fn {negative['test']}" not in path.read_text():
                failures.append(
                    f"missing negative test {negative['file']}::{negative['test']}"
                )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalog", nargs="?", default=str(CATALOG_PATH),
                        help="catalog path (default: library/set/catalog.json)")
    args = parser.parse_args()
    catalog_path = Path(args.catalog)
    if not catalog_path.is_absolute():
        catalog_path = ROOT / catalog_path
    try:
        catalog = json.loads(catalog_path.read_text())
    except (OSError, json.JSONDecodeError) as err:
        print(f"cannot read catalog {catalog_path}: {err}", file=sys.stderr)
        return 2

    failures: list[str] = []
    if catalog_path.resolve() != CATALOG_PATH.resolve():
        failures.append(f"unexpected catalog path {catalog_path}")
    for field, expected in RELEASE.items():
        if catalog.get(field) != expected:
            failures.append(f"{field} is {catalog.get(field)!r}; expected {expected!r}")
    if catalog.get("toolchain") != toolchain():
        failures.append("checker/toolchain fingerprint mismatch")
    if catalog.get("fixed_axioms") != FIXED_AXIOMS:
        failures.append("fixed_axioms metadata differs from the audited evidence table")
    check_evidence(failures)

    sources = sorted(SET_ROOT.rglob("*.zp"))
    expected_sources = {str(p.relative_to(ROOT)) for p in sources}
    modules = catalog.get("modules")
    entries = catalog.get("entries")
    if not isinstance(modules, list) or not isinstance(entries, list) or not entries:
        print("catalog has no modules/entries", file=sys.stderr)
        return 2
    if not all(isinstance(m, dict) for m in modules):
        failures.append("invalid modules list")
        modules = []
    if not all(isinstance(e, dict) for e in entries):
        failures.append("invalid entries list")
        entries = []
    module_names = [m.get("module") for m in modules]
    if len(module_names) != len(set(module_names)):
        failures.append("duplicate module names")
    if set(module_names) != expected_sources:
        failures.append(
            "module coverage mismatch: "
            f"missing={sorted(expected_sources - set(module_names))} "
            f"extra={sorted(set(module_names) - expected_sources)}"
        )
    if any(name not in PUBLIC_EXPORTS for name in module_names):
        failures.append("module missing from PUBLIC_EXPORTS")
    for name, expected_exports in PUBLIC_EXPORTS.items():
        module = next((m for m in modules if m.get("module") == name), None)
        if module is None:
            continue
        if module.get("exports") != expected_exports:
            failures.append(f"{name}: module exports mismatch")
        source = ROOT / name
        if source.is_file():
            if module.get("terms") != terms_of(source):
                failures.append(f"{name}: term list mismatch")
            if module.get("theory") not in {"zf", "zfc"}:
                failures.append(f"{name}: invalid theory")
            if module.get("clients") != example_clients(source):
                failures.append(f"{name}: client list mismatch")

    seen_ids: set[str] = set()
    entry_groups: dict[str, list[dict]] = {}
    for item in entries:
        ident = item.get("id")
        source = item.get("source")
        export = item.get("export")
        if (not isinstance(ident, str) or not ident or ident in seen_ids
                or source != item.get("module")
                or not isinstance(export, str) or item.get("step") != export
                or item.get("theory") not in {"zf", "zfc"}
                or not isinstance(item.get("expected_rpn"), str)
                or not isinstance(item.get("proposition"), str)
                or not isinstance(item.get("classical"), bool)
                or not isinstance(item.get("conservative_axioms"), list)
                or not isinstance(item.get("clients"), list)
                or not isinstance(item.get("verification"), dict)):
            failures.append(f"{ident!r}: invalid or duplicate metadata")
            continue
        seen_ids.add(ident)
        entry_groups.setdefault(source, []).append(item)
        verified = item["verification"]
        if (not isinstance(verified.get("steps"), int) or verified["steps"] < 1
                or "exact_dag" not in verified):
            failures.append(f"{ident}: invalid verification block")
    if set(entry_groups) != expected_sources:
        failures.append(
            "entry source coverage mismatch: "
            f"missing={sorted(expected_sources - set(entry_groups))} "
            f"extra={sorted(set(entry_groups) - expected_sources)}"
        )
    for module in modules:
        name = module.get("module")
        group = entry_groups.get(name, [])
        if sorted(item["export"] for item in group) != sorted(module.get("exports", [])):
            failures.append(f"{name}: module/entry exports disagree")
        if any(item.get("theory") != module.get("theory") for item in group):
            failures.append(f"{name}: entry/module theory disagree")
        if any(item.get("clients") != module.get("clients") for item in group):
            failures.append(f"{name}: entry/module clients disagree")

    for source_name, group in entry_groups.items():
        path = (ROOT / source_name).resolve()
        if not path.is_file() or not path.is_relative_to(SET_ROOT.resolve()):
            failures.append(f"{source_name}: source outside library/set or missing")
            continue
        report = replay(path)
        deps = dependency_hashes(path)
        digest = sha256(path)
        for item in group:
            ident = item["id"]
            verified = item["verification"]
            if (not report.get("ok")
                    or report.get("step_count") != verified.get("steps")):
                failures.append(f"{ident}: replay failed or step count changed")
                continue
            if (verified.get("input_sha256") != digest
                    or verified.get("dependency_sha256") != deps):
                failures.append(f"{ident}: source/dependency digest mismatch")
                continue
            if report.get("theory") != item.get("theory"):
                failures.append(f"{ident}: theory disagrees with checker")
                continue
            if item.get("export") not in PUBLIC_EXPORTS[source_name]:
                failures.append(f"{ident}: export not in public export table")
                continue
            if not has_export(report, item["export"]):
                failures.append(f"{ident}: export missing from proof DAG")
                continue
            try:
                count, axioms = dag_footprint(report, item["export"])
                exported = export_trace_step(report, item["export"])
            except (ValueError, TypeError) as err:
                failures.append(f"{ident}: exact DAG audit: {err}")
                continue
            exact = {"version": 1, "dependency_nodes": count, "axiom_footprint": axioms}
            if verified.get("exact_dag") != exact:
                failures.append(f"{ident}: exact DAG footprint mismatch")
                continue
            if item.get("conservative_axioms") != axioms:
                failures.append(f"{ident}: conservative axiom list mismatch")
                continue
            if item.get("classical") != ("ax_lem" in axioms):
                failures.append(f"{ident}: classical flag disagrees with footprint")
                continue
            if (exported.get("hypotheses") != []
                    or exported.get("prop") != item.get("expected_rpn")):
                failures.append(f"{ident}: expected closed RPN mismatch")
                continue
            print(f"OK   {ident}: {report['step_count']} steps, {count} DAG nodes")

    if failures:
        for failure in failures:
            print(f"FAIL: {failure}")
        print(f"{len(failures)} catalog check(s) failed")
        return 1
    print(
        f"verified {len(entries)} catalog entries from {len(entry_groups)} set sources "
        f"with {len(FIXED_AXIOMS)} fixed axioms"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
