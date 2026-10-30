#!/usr/bin/env python3
"""Regression checks for proof-DAG footprint extraction."""
import unittest

from pa_dag_footprint import footprint, export_trace_step


class FootprintTests(unittest.TestCase):
    def setUp(self):
        self.report = {"proof_dag": {"version": 1, "status": "complete", "root": 3,
            "exports": {"out": 3, "open": 2}, "nodes": [
                {"id": 0, "rule": "ax_dead", "parents": [], "closed": True},
                {"id": 1, "rule": "ax_live", "parents": [], "closed": True},
                {"id": 2, "rule": "assume", "parents": [], "closed": False},
                {"id": 3, "rule": "deduct", "parents": [1, 2], "closed": True},
            ]}}

    def test_only_transitive_ancestors_contribute(self):
        self.assertEqual(footprint(self.report, "out"), (3, ["ax_live"]))
        self.assertEqual(footprint(self.report), (3, ["ax_live"]))

    def test_export_trace_identity_fails_closed(self):
        dag = self.report["proof_dag"]
        dag["nodes"][3]["name"] = "out#2"
        self.report["steps"] = [
            {"name": "out#1", "rule": "ax_live", "hypotheses": []},
            {"name": "out#2", "rule": "import/cached/deduct", "hypotheses": []},
        ]
        self.assertEqual(export_trace_step(self.report, "out"), self.report["steps"][1])
        dag["nodes"][3]["name"] = "other"
        with self.assertRaises(ValueError):
            export_trace_step(self.report, "out")
        dag["nodes"][3]["name"] = "out#1"
        with self.assertRaises(ValueError):
            export_trace_step(self.report, "out")
        dag["nodes"][3]["name"] = "out#2"
        self.report["steps"].append(self.report["steps"][1].copy())
        with self.assertRaises(ValueError):
            export_trace_step(self.report, "out")
        self.report["steps"].pop()
        self.report["steps"][1]["hypotheses"] = ["p"]
        with self.assertRaises(ValueError):
            export_trace_step(self.report, "out")

    def test_unavailable_or_invalid_graphs_fail_closed(self):
        self.report["proof_dag"]["status"] = "unavailable"
        with self.assertRaises(ValueError):
            footprint(self.report, "out")
        self.report["proof_dag"]["status"] = "complete"
        self.report["proof_dag"]["nodes"][3]["parents"] = [3]
        with self.assertRaises(ValueError):
            footprint(self.report, "out")

    def test_open_or_unknown_export_is_rejected(self):
        with self.assertRaises(ValueError):
            footprint(self.report, "open")
        with self.assertRaises(ValueError):
            footprint(self.report, "missing")


if __name__ == "__main__":
    unittest.main()
