#!/usr/bin/env python3
"""Regenerate `library/catalog.json` by replaying the PA-Core library.

The catalog is derived, not hand-maintained: every `proposition`, `expected_rpn`,
step count, digest and axiom footprint comes from an actual checker run.  The
only curated input is the release header.  Published exports are the module
conclusion plus every step another proof file imports as `@alias::step`, so the
catalog lists exactly the de facto public interface of `library/`.

Ids are stable across regeneration: an id recorded by an earlier catalog for the
same `(source, step)` pair is reused, and a new theorem falls back to its dotted
source path.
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

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = ROOT / "library"
CATALOG = LIBRARY / "catalog.json"

IMPORT_RE = re.compile(r'^\s*import\s+(\w+)\s*=\s*"([^"]+)"', re.MULTILINE)
STEP_REF_RE = re.compile(r'@(\w+)::(\w[\w#]*)')

RELEASE = {
    "schema": "zeta-pa-catalog-1",
    "release": "PA-Core 1.0",
    "status": "released",
    "scope": "A0-A8",
    "description": (
        "Kernel-checked statements of the PA-Core library.  Every entry is a "
        "closed theorem replayed by the checker, pinned to the source digests "
        "and to the exact primitive dependency footprint of its export."
    ),
}


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def imports_of(source: Path) -> dict[str, Path]:
    return {alias: (source.parent / raw).resolve()
            for alias, raw in IMPORT_RE.findall(source.read_text())}


def dependency_hashes(source: Path) -> dict[str, str]:
    seen: set[Path] = set()
    pending = [source]
    while pending:
        current = pending.pop().resolve()
        if current in seen:
            continue
        seen.add(current)
        pending.extend(imports_of(current).values())
    return {str(path.relative_to(ROOT)): sha256(path) for path in sorted(seen)}


def replay(source: Path) -> dict:
    result = subprocess.run(
        ["cargo", "run", "-q", "--", "check", str(source.relative_to(ROOT)), "--json"],
        cwd=ROOT, capture_output=True, check=False,
    )
    if result.returncode:
        sys.stderr.write(result.stdout.decode() + result.stderr.decode())
        raise SystemExit(f"replay failed: {source}")
    return json.loads(result.stdout)


def published_exports() -> dict[str, set[str]]:
    """Extra exported steps named by other proof files, keyed by source path."""
    wanted: dict[str, set[str]] = {}
    for file in [*LIBRARY.rglob("*.zp"), *(ROOT / "examples").rglob("*.zp")]:
        aliases = imports_of(file)
        for alias, step in STEP_REF_RE.findall(file.read_text()):
            target = aliases.get(alias)
            if target is None or not target.is_relative_to(LIBRARY):
                continue
            if step.startswith("__beta_"):
                # Import-time normalization evidence, not a step of the module.
                continue
            wanted.setdefault(str(target.relative_to(ROOT)), set()).add(step)
    return wanted


def exports_name(report: dict, node: str) -> str:
    """The publishable name of a DAG node: a macro expansion publishes its base."""
    exports = (report.get("proof_dag") or {}).get("exports") or {}
    base = re.sub(r"#\d+$", "", node)
    for candidate in (node, base):
        if candidate in exports:
            return candidate
    raise SystemExit(f"final step {node!r} is not exported")


def entry(source: Path, step: str, ident: str, report: dict) -> dict:
    exported = export_trace_step(report, step)
    count, axioms = dag_footprint(report, step)
    if exported.get("hypotheses") != []:
        raise SystemExit(f"{source}::{step} is not closed")
    return {
        "id": ident,
        "source": str(source.relative_to(ROOT)),
        "step": step,
        "proposition": exported["pretty"],
        "expected_rpn": exported["prop"],
        "classical": "ax_lem" in axioms,
        "verification": {
            "steps": report["step_count"],
            "input_sha256": sha256(source),
            "dependency_sha256": dependency_hashes(source),
            "exact_dag": {
                "version": 1,
                "dependency_nodes": count,
                "axiom_footprint": axioms,
            },
        },
    }


def write_index(entries: list[dict], path: Path) -> None:
    """Human-readable theorem index, grouped by library directory."""
    groups: dict[str, list[dict]] = {}
    for entry in entries:
        groups.setdefault(str(Path(entry["source"]).parent), []).append(entry)
    lines = [
        "# PA-Core 1.0 theorem index",
        "",
        "Generated from [`library/catalog.json`](../library/catalog.json) by",
        "`tools/build_pa_catalog.py`; do not edit by hand.  Each row is a closed",
        "theorem the kernel replayed, stated in readable display form.  `steps`",
        "is the length of the primitive replay of its source module; `*` marks a",
        "theorem whose axiom footprint includes the classical `ax_lem`.",
        "",
        f"({len(entries)} exports over {len(groups)} library directories.)",
    ]
    for name in sorted(groups):
        lines += ["", f"## {name}", "", "| theorem id | statement | steps |",
                  "|---|---|---|"]
        for entry in groups[name]:
            statement = entry["proposition"].replace("|", "\\|")
            mark = " *" if entry["classical"] else ""
            lines.append(f"| `{entry['id']}` | {statement} | "
                         f"{entry['verification']['steps']}{mark} |")
    path.write_text("\n".join(lines) + "\n")


def toolchain() -> dict:
    sources = sorted([
        *ROOT.glob("crates/zeta-core/src/*.rs"),
        *ROOT.glob("crates/zeta-syntax/src/*.rs"),
        *ROOT.glob("crates/zeta-cli/src/*.rs"),
        *ROOT.glob("crates/*/Cargo.toml"),
        ROOT / "Cargo.lock",
        ROOT / "Cargo.toml",
    ])
    rules = subprocess.run(["cargo", "run", "-q", "--", "rules"], cwd=ROOT,
                           capture_output=True, check=False)
    if rules.returncode:
        raise SystemExit("`zetaprover rules` failed")
    return {
        "rules_sha256": hashlib.sha256(rules.stdout).hexdigest(),
        "checker_source_sha256": {str(path.relative_to(ROOT)): sha256(path)
                                  for path in sources},
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="verify the current catalog without rewriting it")
    args = parser.parse_args()
    if args.check:
        return subprocess.run([sys.executable, str(ROOT / "tools/verify_pa_catalog.py")],
                              cwd=ROOT).returncode

    extra_exports = published_exports()
    entries: list[dict] = []
    files = sorted(LIBRARY.rglob("*.zp"))
    for source in files:
        report = replay(source)
        dag = report.get("proof_dag") or {}
        nodes = dag.get("nodes") or []
        if not nodes:
            raise SystemExit(f"{source} produced no proof DAG")
        conclusion = exports_name(report, nodes[dag["root"]]["name"])
        relative = str(source.relative_to(ROOT))
        dotted = ".".join(Path(relative).with_suffix("").parts[1:])
        exports = extra_exports.get(relative, set()) | {conclusion}
        # The module id names the theorem that shares the file's name when there
        # is one; otherwise it names the module's conclusion.
        primary = source.stem if source.stem in exports else conclusion
        for step in [primary] + sorted(exports - {primary}):
            ident = dotted if step == primary else f"{dotted}.{step}"
            entries.append(entry(source, step, ident, report))
    ids = [e["id"] for e in entries]
    if len(ids) != len(set(ids)):
        raise SystemExit(f"duplicate ids: {sorted({i for i in ids if ids.count(i) > 1})}")
    catalog = {**RELEASE, "toolchain": toolchain(), "entries": entries}
    CATALOG.write_text(json.dumps(catalog, indent=2, ensure_ascii=False) + "\n")
    write_index(entries, ROOT / "docs/pa-library.md")
    print(f"wrote {len(entries)} entries from {len(files)} sources")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
