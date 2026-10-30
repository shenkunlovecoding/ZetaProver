#!/usr/bin/env python3
"""Extract the exact per-export primitive dependency footprint from a proof_dag
version 1 report: number of ancestor nodes and the `ax_*` rules they use.

Malformed, incomplete or inconsistent graphs raise instead of returning an
empty footprint.
"""
from __future__ import annotations

import argparse
import json
import re
import sys


def export_trace_step(report: dict, export: str | None = None) -> dict:
    """Resolve the DAG export to exactly one matching primitive trace step."""
    dag = report.get("proof_dag")
    if not isinstance(dag, dict) or dag.get("version") != 1 or dag.get("status") != "complete":
        raise ValueError("complete proof_dag version 1 is required")
    nodes, exports, steps = dag.get("nodes"), dag.get("exports"), report.get("steps")
    if not isinstance(nodes, list) or not isinstance(exports, dict) or not isinstance(steps, list):
        raise ValueError("missing DAG nodes, exports, or trace")
    root = dag.get("root") if export is None else exports.get(export)
    if type(root) is not int or not 0 <= root < len(nodes) or not isinstance(nodes[root], dict):
        raise ValueError("unknown or invalid export node")
    node = nodes[root]
    name = node.get("name")
    if not isinstance(name, str) or not name:
        raise ValueError("export DAG node has no name")
    if export is not None and name != export and not re.fullmatch(re.escape(export) + r"#[1-9][0-9]*", name):
        # An import alias denotes its nested file's final exported step.
        if not name.startswith(export + "::"):
            raise ValueError("export DAG node name does not match export")
    matches = [step for step in steps if isinstance(step, dict) and step.get("name") == name]
    if len(matches) != 1:
        raise ValueError("export DAG node does not uniquely match trace")
    step = matches[0]
    rule = step.get("rule")
    hyps = step.get("hypotheses")
    if (not isinstance(rule, str) or rule.split("/")[-1] != node.get("rule")
            or not isinstance(hyps, list) or type(node.get("closed")) is not bool
            or node["closed"] != (not hyps)):
        raise ValueError("export DAG node disagrees with trace rule or hypotheses")
    if export is not None and name.startswith(export + "#"):
        macro_steps = [s for s in steps if isinstance(s, dict) and isinstance(s.get("name"), str)
                       and re.fullmatch(re.escape(export) + r"#[1-9][0-9]*", s["name"])]
        if macro_steps[-1:] != [step]:
            raise ValueError("export DAG node is not the final macro step")
    return step


def footprint(report: dict, export: str | None = None) -> tuple[int, list[str]]:
    dag = report.get("proof_dag")
    if not isinstance(dag, dict) or dag.get("version") != 1 or dag.get("status") != "complete":
        raise ValueError("complete proof_dag version 1 is required")
    nodes = dag.get("nodes")
    exports = dag.get("exports")
    if not isinstance(nodes, list) or not isinstance(exports, dict):
        raise ValueError("missing DAG nodes or exports")
    for i, node in enumerate(nodes):
        if (not isinstance(node, dict) or type(node.get("id")) is not int
                or node["id"] != i or not isinstance(node.get("rule"), str)
                or not isinstance(node.get("closed"), bool)
                or not isinstance(node.get("parents"), list)
                or any(type(parent) is not int or parent < 0 or parent >= i
                       for parent in node["parents"])):
            raise ValueError(f"invalid or non-topological DAG node {i}")
    root = dag.get("root") if export is None else exports.get(export)
    if type(root) is not int or not 0 <= root < len(nodes):
        raise ValueError("unknown or invalid export node")
    if not nodes[root]["closed"]:
        raise ValueError("export is not closed")
    seen: set[int] = set()
    pending = [root]
    axioms: set[str] = set()
    while pending:
        i = pending.pop()
        if i in seen:
            continue
        seen.add(i)
        node = nodes[i]
        if node["rule"].startswith("ax_"):
            axioms.add(node["rule"])
        pending.extend(node["parents"])
    return len(seen), sorted(axioms)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", help="successful checker --json report")
    parser.add_argument("--export", help="named exported step; defaults to final root")
    args = parser.parse_args()
    try:
        with open(args.report, encoding="utf-8") as f:
            report = json.load(f)
        if not report.get("ok"):
            raise ValueError("checker report is not successful")
        export_trace_step(report, args.export)
        count, axioms = footprint(report, args.export)
    except (OSError, ValueError, TypeError, json.JSONDecodeError) as err:
        print(f"error: {err}", file=sys.stderr)
        return 1
    print(json.dumps({"export": args.export, "dependency_nodes": count,
                      "axiom_footprint": axioms}, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
