#!/usr/bin/env python3
"""Check pinned input provenance and headline output tables without raw redistribution."""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
RESULTS = ROOT / "results"
EXPECTED_INPUT_SHA = "609f904f4b6ae32129388da89d036e00bac511ad94223d2be1e58fc2b45b55cd"
EXPECTED_COMMIT = "52cb829c7a2efb2d659285c4b1768d191d97f8d2"
EXPECTED_ROWS = 24_008
EXPECTED_ANALYSIS_ROWS = 2_278
EXPECTED_TASKS = {"GPT-4 0314": 155, "o1-preview": 154}
EXPECTED_RATIOS = {
    "GPT-4 0314": {
        "source_success_contingent": 0.9822204331,
        "deploy_all_then_fallback": 1.0804529142,
        "repeated_task_plugin": 0.9955843009,
        "repeated_task_lcb90": 0.9936263727,
    },
    "o1-preview": {
        "source_success_contingent": 0.9039621101,
        "deploy_all_then_fallback": 0.9890481189,
        "repeated_task_plugin": 0.9289362606,
        "repeated_task_lcb90": 0.9364220880,
    },
}


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def check_close(actual: float, expected: float, label: str, tol: float = 1e-6) -> None:
    if abs(actual - expected) > tol:
        raise AssertionError(f"{label}: {actual} != {expected}")


def check_input(path: Path) -> None:
    actual_hash = digest(path)
    if actual_hash != EXPECTED_INPUT_SHA:
        raise AssertionError(f"METR input SHA-256 mismatch: {actual_hash}")
    with path.open("rb") as stream:
        count = sum(1 for _ in stream)
    if count != EXPECTED_ROWS:
        raise AssertionError(f"METR source rows: {count} != {EXPECTED_ROWS}")


def check_outputs() -> None:
    verdict = json.loads((RESULTS / "verdict.json").read_text(encoding="utf-8"))
    if verdict["source_commit"] != EXPECTED_COMMIT:
        raise AssertionError("source commit mismatch")
    if verdict["source_sha256"] != EXPECTED_INPUT_SHA:
        raise AssertionError("result provenance hash mismatch")
    if verdict["source_rows"] != EXPECTED_ROWS:
        raise AssertionError("result source row count mismatch")
    if verdict["analysis_rows"] != EXPECTED_ANALYSIS_ROWS:
        raise AssertionError("analysis row count mismatch")
    if verdict["analysis_tasks"] != EXPECTED_TASKS:
        raise AssertionError("agent-task counts mismatch")

    with (RESULTS / "task_policy_cells.csv").open(newline="", encoding="utf-8") as stream:
        cells = list(csv.DictReader(stream))
    if len(cells) != sum(EXPECTED_TASKS.values()):
        raise AssertionError("task-cell table row count mismatch")
    if sum(int(row["attempts"]) for row in cells) != EXPECTED_ANALYSIS_ROWS:
        raise AssertionError("task-cell attempt counts do not sum to analysis rows")

    with (RESULTS / "policy_summary.csv").open(newline="", encoding="utf-8") as stream:
        summaries = list(csv.DictReader(stream))
    primary = {
        (row["alias"], row["policy"]): float(row["cost_ratio"])
        for row in summaries if row["weighting"] == "equal_task_weight"
    }
    for alias, policies in EXPECTED_RATIOS.items():
        for policy, expected in policies.items():
            check_close(primary[(alias, policy)], expected, f"{alias}/{policy}")
            check_close(
                verdict["cost_ratios"][alias][policy], expected,
                f"verdict/{alias}/{policy}",
            )

    with (RESULTS / "validation_depths.csv").open(newline="", encoding="utf-8") as stream:
        depths = list(csv.DictReader(stream))
    if len(depths) != 8:
        raise AssertionError("expected four validation depths for each of two agents")
    o1_first = next(
        row for row in depths
        if row["alias"] == "o1-preview" and row["validation_attempts_per_task"] == "1"
    )
    check_close(float(o1_first["cost_ratio"]), 0.9499112633, "o1 one-run ratio")
    check_close(float(o1_first["break_even_future_cycles"]), 2.2825714679,
                "o1 one-run payback")

    with (RESULTS / "repeated_policy_two_stage_bootstrap_summary.csv").open(
        newline="", encoding="utf-8"
    ) as stream:
        intervals = list(csv.DictReader(stream))
    o1_plugin = next(
        row for row in intervals
        if row["alias"] == "o1-preview" and row["policy"] == "repeated_task_plugin"
    )
    if not (float(o1_plugin["high"]) < 1 and float(o1_plugin["low"]) < 1):
        raise AssertionError("o1 two-stage sensitivity no longer below human-only")
    check_close(float(o1_plugin["low"]), 0.8668496939636009,
                "corrected o1 validation-resampling low")
    check_close(float(o1_plugin["high"]), 0.9670066133168884,
                "corrected o1 validation-resampling high")

    with (RESULTS / "human_score_sensitivity.csv").open(
        newline="", encoding="utf-8"
    ) as stream:
        human_score_rows = list(csv.DictReader(stream))
    diagnostic = {
        (row["alias"], row["policy"]): row for row in human_score_rows
    }
    for alias, tasks, ratio in (
        ("GPT-4 0314", 142, 0.9932238351583814),
        ("o1-preview", 141, 0.9199145221401362),
    ):
        row = diagnostic[(alias, "repeated_task_plugin")]
        if int(row["tasks"]) != tasks or int(row["excluded_cells"]) != 13:
            raise AssertionError(f"human-score diagnostic cell count: {alias}")
        check_close(float(row["cost_ratio"]), ratio,
                    f"human-score diagnostic plug-in ratio: {alias}")

    for stem in (
        "fig_policy_costs", "fig_routing_map", "fig_validation_frontier",
        "fig_verification_frontier", "fig_joint_workflow_frontier",
    ):
        for suffix in ("pdf", "png"):
            path = RESULTS / f"{stem}.{suffix}"
            if not path.is_file() or path.stat().st_size < 1_000:
                raise AssertionError(f"missing or empty figure: {path.name}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", required=True, type=Path)
    args = parser.parse_args()
    check_input(args.runs)
    check_outputs()
    print("Pinned input, sample flow, primary ratios, validation, corrected bootstrap, human-score diagnostic, and figures: PASS")


if __name__ == "__main__":
    main()
