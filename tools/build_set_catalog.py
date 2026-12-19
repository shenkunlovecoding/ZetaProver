#!/usr/bin/env python3
"""Regenerate the independent ZFC set-library catalog and theorem index.

The catalog is derived by replaying every `.zp` module under `library/set/`.
Each entry records a closed public export, its source module, theory (zf/zfc),
canonical RPN, conservative primitive axiom footprint, exact DAG verification
data and independent clients under `examples/`.  Fixed ZF/ZFC axioms are
listed with positive and negative evidence references.  The PA catalogs and
their scopes are untouched.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

from build_pa_catalog import (
    dependency_hashes,
    imports_of,
    proof_files,
    replay,
    sha256,
    toolchain,
)
from pa_dag_footprint import export_trace_step, footprint as dag_footprint

ROOT = Path(__file__).resolve().parents[1]
SET_ROOT = ROOT / "library" / "set"
CATALOG_PATH = SET_ROOT / "catalog.json"
INDEX_PATH = ROOT / "docs" / "set-library.md"

RELEASE = {
    "schema": "zeta-set-catalog-1",
    "release": "ZFC Set Library 1.0",
    "status": "released",
    "scope": "ZF/ZFC Z0-Z4",
    "extension_status": "in-progress",
    "description": (
        "Kernel-checked ZF/ZFC set-theory library.  Each entry names its module, "
        "public export, theory, canonical RPN, conservative primitive axiom "
        "footprint, exact dependency verification and independent clients.  "
        "Z0-Z4 axioms and the ordered-pair/function/Cantor/choice library are "
        "released; later omega arithmetic extensions remain in progress."
    ),
}

PUBLIC_EXPORTS = {
    "library/set/logic/or_idem.zp": ["or_idem"],
    "library/set/empty_unique.zp": ["empty_unique"],
    "library/set/empty_exists_unique.zp": ["empty_exists_unique"],
    "library/set/pair_unique.zp": ["pair_unique"],
    "library/set/singleton_exists.zp": ["singleton_exists"],
    "library/set/singleton_unique.zp": ["singleton_unique"],
    "library/set/subset_antisym.zp": ["subset_antisym"],
    "library/set/intersection.zp": ["intersection_exists"],
    "library/set/russell.zp": ["no_universal_set"],
    "library/set/pair_exists_unique.zp": ["pair_exists_unique"],
    "library/set/replacement_singleton.zp": ["singleton_image_exists"],
    "library/set/union.zp": ["union_exists", "binary_union_exists"],
    "library/set/power.zp": ["power_exists", "power_self_mem"],
    "library/set/foundation.zp": ["foundation_regular", "no_self_membership"],
    "library/set/infinity.zp": [
        "infinity_exists", "succ_unique", "inductive_has_empty", "inductive_closed",
    ],
    "library/set/omega.zp": [
        "omega_exists", "omega_minimal", "omega_inductive", "omega_unique",
        "omega_independent",
    ],
    "library/set/omega_induction.zp": ["omega_induction"],
    "library/set/ordered_pair.zp": ["kpair_exists", "kpair_injective"],
    "library/set/cartesian.zp": ["cartesian_exists"],
    "library/set/relation.zp": ["pairin_endpoints", "function_value_unique"],
    "library/set/cantor.zp": ["diagonal_in_power", "cantor_no_surjection"],
    "library/set/choice.zp": [
        "choice_selector_exists", "selector_restrict_union",
        "choice_selector_in_given_union", "choice_selector_in_union",
    ],
    "library/set/choice_function.zp": ["choice_function_exists"],
}

Z1_NEG_PA = {
    "file": "crates/zeta-core/tests/set_axioms.rs",
    "test": "set_axioms_are_rejected_in_pa_without_pollution",
}
Z1_NEG_TYPE = {
    "file": "crates/zeta-core/tests/set_axioms.rs",
    "test": "set_axioms_reject_prop_and_function_arguments_and_roll_back",
}
Z2_NEG_POS = {
    "file": "crates/zeta-core/tests/separation_replacement.rs",
    "test": "positive_first_order_predicates_and_relations_are_accepted",
}
Z2_NEG_NONFO = {
    "file": "crates/zeta-core/tests/separation_replacement.rs",
    "test": "non_first_order_predicates_and_relations_are_rejected",
}
Z2_NEG_ERASE = {
    "file": "crates/zeta-core/tests/separation_replacement.rs",
    "test": "k_erased_hidden_parameters_are_scanned_before_erasure",
}
Z2_NEG_BUDGET = {
    "file": "crates/zeta-core/tests/separation_replacement.rs",
    "test": "mode_budget_exhaustion_is_reported_and_rolled_back",
}
Z3_NEG_PA = {
    "file": "crates/zeta-core/tests/zf_axioms.rs",
    "test": "set_axioms_are_rejected_in_pa_before_sort_inference",
}
Z3_NEG_TYPE = {
    "file": "crates/zeta-core/tests/zf_axioms.rs",
    "test": "invalid_sort_arguments_reject_with_rollback",
}

FIXED_AXIOMS = [
    {
        "name": "ax_ext",
        "theories": ["zf", "zfc"],
        "stage": "Z1",
        "positive": ["library/set/empty_unique.zp"],
        "negative": [Z1_NEG_PA, Z1_NEG_TYPE],
    },
    {
        "name": "ax_empty",
        "theories": ["zf", "zfc"],
        "stage": "Z1",
        "positive": ["library/set/empty_exists_unique.zp"],
        "negative": [Z1_NEG_PA, Z1_NEG_TYPE],
    },
    {
        "name": "ax_pair",
        "theories": ["zf", "zfc"],
        "stage": "Z1",
        "positive": ["library/set/pair_unique.zp", "library/set/singleton_exists.zp"],
        "negative": [Z1_NEG_PA, Z1_NEG_TYPE],
    },
    {
        "name": "ax_sep",
        "theories": ["zf", "zfc"],
        "stage": "Z2",
        "positive": ["library/set/intersection.zp", "library/set/russell.zp"],
        "negative": [Z2_NEG_NONFO, Z2_NEG_ERASE, Z2_NEG_BUDGET],
    },
    {
        "name": "ax_repl",
        "theories": ["zf", "zfc"],
        "stage": "Z2",
        "positive": ["library/set/replacement_singleton.zp"],
        "negative": [Z2_NEG_NONFO, Z2_NEG_ERASE, Z2_NEG_BUDGET],
    },
    {
        "name": "ax_union",
        "theories": ["zf", "zfc"],
        "stage": "Z3",
        "positive": ["library/set/union.zp", "library/set/cartesian.zp"],
        "negative": [Z3_NEG_PA, Z3_NEG_TYPE],
    },
    {
        "name": "ax_power",
        "theories": ["zf", "zfc"],
        "stage": "Z3",
        "positive": ["library/set/power.zp", "library/set/cartesian.zp"],
        "negative": [Z3_NEG_PA, Z3_NEG_TYPE],
    },
    {
        "name": "ax_infinity",
        "theories": ["zf", "zfc"],
        "stage": "Z3",
        "positive": ["library/set/infinity.zp", "library/set/omega.zp"],
        "negative": [Z3_NEG_PA, Z3_NEG_TYPE],
    },
    {
        "name": "ax_foundation",
        "theories": ["zf", "zfc"],
        "stage": "Z3",
        "positive": ["library/set/foundation.zp"],
        "negative": [Z3_NEG_PA, Z3_NEG_TYPE],
    },
    {
        "name": "ax_choice",
        "theories": ["zfc"],
        "stage": "Z4",
        "positive": ["library/set/choice.zp", "examples/set/choice_client.zp"],
        "negative": [
            {
                "file": "crates/zeta-core/tests/choice.rs",
                "test": "choice_is_rejected_in_pa_and_zf_before_sort_inference",
            },
            {
                "file": "crates/zeta-syntax/tests/z4_choice.rs",
                "test": "pa_and_zf_script_calls_reject_choice_with_theory_diagnostics",
            },
            {
                "file": "crates/zeta-syntax/tests/z4_choice.rs",
                "test": "zf_cannot_import_a_zfc_choice_script_but_zfc_can_use_a_zf_import",
            },
        ],
    },
]

TERM_RE = re.compile(r"^\s*term\s+([A-Za-z_][A-Za-z0-9_]*)\s*=", re.MULTILINE)


def source_files() -> list[Path]:
    return sorted(SET_ROOT.rglob("*.zp"))


def terms_of(source: Path) -> list[str]:
    return sorted(set(TERM_RE.findall(source.read_text())))


def dependency_paths(source: Path) -> set[Path]:
    seen: set[Path] = set()
    pending = [source.resolve()]
    while pending:
        current = pending.pop()
        if current in seen:
            continue
        seen.add(current)
        pending.extend(imports_of(current).values())
    return seen


def example_clients(source: Path) -> list[str]:
    target = source.resolve()
    clients: list[str] = []
    for file in sorted((ROOT / "examples").rglob("*.zp")):
        # Math clients have a separate per-export catalog. Their transitive
        # imports are not independent clients of every Z0–Z4 dependency.
        if file.is_relative_to(ROOT / 'examples/math'):
            continue
        if target in dependency_paths(file):
            clients.append(str(file.relative_to(ROOT)))
    return clients


def has_export(report: dict, step: str) -> bool:
    exports = (report.get("proof_dag") or {}).get("exports") or {}
    return step in exports


def entry(source: Path, export: str, ident: str, report: dict, clients: list[str]) -> dict:
    exported = export_trace_step(report, export)
    count, axioms = dag_footprint(report, export)
    if exported.get("hypotheses") != []:
        raise SystemExit(f"{source}::{export} is not closed")
    theory = report.get("theory")
    if theory not in {"zf", "zfc"}:
        raise SystemExit(f"{source} has unsupported theory {theory!r}")
    return {
        "id": ident,
        "module": str(source.relative_to(ROOT)),
        "source": str(source.relative_to(ROOT)),
        "export": export,
        "step": export,
        "theory": theory,
        "proposition": exported["pretty"],
        "expected_rpn": exported["prop"],
        "classical": "ax_lem" in axioms,
        "conservative_axioms": axioms,
        "clients": clients,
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


def check_evidence() -> None:
    for axiom in FIXED_AXIOMS:
        for positive in axiom["positive"]:
            if not (ROOT / positive).is_file():
                raise SystemExit(f"missing positive evidence {positive}")
        for negative in axiom["negative"]:
            path = ROOT / negative["file"]
            if not path.is_file():
                raise SystemExit(f"missing negative evidence file {negative['file']}")
            if f"fn {negative['test']}" not in path.read_text():
                raise SystemExit(
                    f"missing negative test {negative['file']}::{negative['test']}"
                )


def build_catalog() -> tuple[dict, int]:
    sources = source_files()
    missing = [str(p.relative_to(ROOT)) for p in sources
               if str(p.relative_to(ROOT)) not in PUBLIC_EXPORTS]
    if missing:
        raise SystemExit(f"set modules missing from PUBLIC_EXPORTS: {missing}")
    entries: list[dict] = []
    modules: list[dict] = []
    for source in sources:
        relative = str(source.relative_to(ROOT))
        report = replay(source)
        if not report.get("ok"):
            raise SystemExit(f"replay failed: {source}")
        theory = report.get("theory")
        if theory not in {"zf", "zfc"}:
            raise SystemExit(f"{source} has unsupported theory {theory!r}")
        exports = PUBLIC_EXPORTS[relative]
        if len(exports) != len(set(exports)):
            raise SystemExit(f"duplicate public exports for {relative}")
        for export in exports:
            if not has_export(report, export):
                raise SystemExit(f"{relative}: public export {export!r} is not exported")
        clients = example_clients(source)
        dotted = ".".join(Path(relative).with_suffix("").parts[1:])
        source_entries: list[dict] = []
        for export in exports:
            primary = export == source.stem or export == exports[-1]
            # Stable primary ids follow the source path for the module conclusion.
            if export == exports[-1]:
                ident = dotted
            else:
                ident = f"{dotted}.{export}"
            item = entry(source, export, ident, report, clients)
            entries.append(item)
            source_entries.append(item)
        modules.append({
            "module": relative,
            "source": relative,
            "theory": theory,
            "terms": terms_of(source),
            "exports": [item["export"] for item in source_entries],
            "clients": clients,
        })
    ids = [item["id"] for item in entries]
    if len(ids) != len(set(ids)):
        raise SystemExit("duplicate catalog ids")
    summary = {
        "modules": len(modules),
        "exports": len(entries),
        "zf_exports": sum(1 for item in entries if item["theory"] == "zf"),
        "zfc_exports": sum(1 for item in entries if item["theory"] == "zfc"),
    }
    catalog = {
        **RELEASE,
        "toolchain": toolchain(),
        "summary": summary,
        "fixed_axioms": FIXED_AXIOMS,
        "modules": modules,
        "entries": entries,
    }
    return catalog, len(sources)


def write_index(catalog: dict) -> None:
    catalog_label = CATALOG_PATH.relative_to(ROOT).as_posix()
    catalog_target = "../" + catalog_label
    lines = [
        "# ZFC Set Library 1.0 theorem index",
        "",
        f"Generated from [`{catalog_label}`]({catalog_target}) by",
        "`tools/build_set_catalog.py`; do not edit by hand.  Each export is a",
        "closed theorem replayed by the kernel, with module, theory, canonical",
        "RPN, conservative primitive axiom footprint and independent clients.",
        "",
        f"Status: **{catalog['status']}**; scope: **{catalog['scope']}**; "
        f"extensions: **{catalog['extension_status']}**.",
        f"({catalog['summary']['exports']} exports over "
        f"{catalog['summary']['modules']} modules: "
        f"{catalog['summary']['zf_exports']} ZF, "
        f"{catalog['summary']['zfc_exports']} ZFC.)",
        "",
        "## Fixed axioms and positive/negative evidence",
    ]
    for axiom in catalog["fixed_axioms"]:
        positive = ", ".join(f"`{p}`" for p in axiom["positive"])
        negatives = []
        for ref in axiom["negative"]:
            negatives.append(f"`{ref['file']}::{ref['test']}`")
        lines += [
            "",
            f"### `{axiom['name']}` — {axiom['stage']} "
            f"({', '.join(t.upper() for t in axiom['theories'])})",
            f"- positive: {positive}",
            f"- negative: {', '.join(negatives)}",
        ]
    groups: dict[str, list[dict]] = {}
    for item in catalog["entries"]:
        groups.setdefault(str(Path(item["module"]).parent), []).append(item)
    lines += ["", "## Exports"]
    for name in sorted(groups):
        lines += ["", f"## {name}"]
        for item in groups[name]:
            clients = ", ".join(f"`{c}`" for c in item["clients"]) or "(transitive library use)"
            axioms = ", ".join(f"`{a}`" for a in item["conservative_axioms"])
            lines += [
                "",
                f"### `{item['id']}` (`{item['export']}`, {item['theory'].upper()})",
                "",
                f"- statement: {item['proposition']}",
                f"- module: `{item['module']}`",
                f"- canonical RPN: `{item['expected_rpn']}`",
                f"- steps: {item['verification']['steps']}",
                f"- conservative axioms: {axioms}",
                f"- independent clients: {clients}",
            ]
    INDEX_PATH.write_text("\n".join(lines) + "\n")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="verify the catalog without rewriting it")
    args = parser.parse_args()
    if args.check:
        return subprocess.run(
            [sys.executable, str(ROOT / "tools" / "verify_set_catalog.py"),
             str(CATALOG_PATH.relative_to(ROOT))],
            cwd=ROOT,
        ).returncode
    check_evidence()
    catalog, source_count = build_catalog()
    CATALOG_PATH.write_text(json.dumps(catalog, indent=2, ensure_ascii=False) + "\n")
    write_index(catalog)
    print(f"wrote {len(catalog['entries'])} entries from {source_count} sources (set)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
