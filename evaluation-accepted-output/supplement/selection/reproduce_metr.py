#!/usr/bin/env python3
"""Independent focal METR reconstruction from pinned JSONL, no network.

This does not import or execute the original analysis code. The original
code specifies the RNG stream (sorted task/alias cells, input row order,
default_rng seed 20260729, 2000 complementary half splits). Here selected means
and their differences are computed directly rather than using weighted vectors.
"""
from pathlib import Path
from collections import defaultdict
import argparse
import csv
import hashlib
import json
import platform
import sys
import time

import numpy as np


SHA = "609f904f4b6ae32129388da89d036e00bac511ad94223d2be1e58fc2b45b55cd"
OLD, NEW = "GPT-4 0314", "o1-preview"
SEED, REPS, WAGE = 20260729, 2000, 200.0
OUTCOMES = ("eligibility_share_change", "within_old_basket", "composition",
            "selected_success_change", "successful_coverage_change")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_csv(path):
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream))


def summary(stage, rows):
    return {"stage": stage, "attempt_rows": len(rows),
            "unique_tasks": len({row["task_id"] for row in rows}),
            "configurations": len({row["alias"] for row in rows})}


def accounting(success, cost, human, evaluation=None):
    evaluation = success if evaluation is None else evaluation
    eligible = success * (WAGE * human[:, None] / 60) >= cost
    count = eligible.sum(axis=0)
    if min(count) == 0:
        raise ValueError("empty selected set")
    old_mean = evaluation[eligible[:, 0], 0].mean()
    new_on_old = evaluation[eligible[:, 0], 1].mean()
    new_mean = evaluation[eligible[:, 1], 1].mean()
    return {
        "eligibility_share_change": float((count[1] - count[0])/len(human)),
        "within_old_basket": float(new_on_old - old_mean),
        "composition": float(new_mean - new_on_old),
        "selected_success_change": float(new_mean - old_mean),
        "successful_coverage_change": float((
            evaluation[eligible[:, 1], 1].sum() -
            evaluation[eligible[:, 0], 0].sum()) / len(human)),
    }, eligible


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--raw", type=Path, required=True)
    parser.add_argument("--project", type=Path, default=Path(__file__).resolve().parent / "reference_outputs")
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parent / "outputs")
    args = parser.parse_args()
    args.raw = args.raw.resolve()
    args.project = args.project.resolve()
    args.output = args.output.resolve()
    start = time.monotonic()
    args.output.mkdir(parents=True, exist_ok=True)
    assert digest(args.raw) == SHA, "pinned input hash mismatch"
    rows = [json.loads(line) for line in args.raw.read_text().splitlines()]
    assert len(rows) == 24008
    nonhuman = [row for row in rows if row["alias"] != "human"]
    positive = [row for row in nonhuman if row["generation_cost"] is not None
                and row["generation_cost"] > 0]
    scored = [row for row in positive if row["score_binarized"] is not None]
    assert {row["score_binarized"] for row in scored} <= {0, 1}
    measured = [row for row in scored if row["human_source"] == "baseline"]
    selected = [row for row in measured if row["alias"] in (OLD, NEW)
                and row["human_minutes"] is not None and row["human_minutes"] > 0]
    by_cell = defaultdict(list)
    for row in selected:
        by_cell[(row["task_id"], row["alias"])].append(row)
    ids = sorted({t for t, a in by_cell if a == OLD} &
                 {t for t, a in by_cell if a == NEW})
    assert len(ids) == 154
    common = [row for row in selected if row["task_id"] in set(ids)]
    assert len(common) == 2273
    flow = [summary(label, sample) for label, sample in [
        ("Raw release", rows), ("Nonhuman runs", nonhuman),
        ("Positive generation cost", positive), ("Binary objective score", scored),
        ("Measured human baseline", measured), ("Exact common task support", common)]]

    success = np.zeros((len(ids), 2))
    cost = np.zeros_like(success)
    human = np.zeros(len(ids))
    attempts = []
    cell_rows = []
    for j, task in enumerate(ids):
        baselines = set()
        for a, alias in enumerate((OLD, NEW)):
            cell = by_cell[(task, alias)]
            baselines.update(row["human_minutes"] for row in cell)
            array = np.array([(row["score_binarized"], row["generation_cost"])
                              for row in cell], dtype=float)
            assert 5 <= len(array) <= 8
            success[j, a] = array[:, 0].mean()
            cost[j, a] = array[:, 1].mean()
            attempts.append((j, a, array))
        assert len(baselines) == 1
        human[j] = baselines.pop()
        cell_rows.append({"task_id": task, "human_minutes": human[j],
                          "success_probability_old": success[j, 0],
                          "success_probability_new": success[j, 1],
                          "attempt_cost_old": cost[j, 0],
                          "attempt_cost_new": cost[j, 1]})
    assert [(ids[j], (OLD, NEW)[a]) for j, a, _ in attempts] == sorted(
        (task, alias) for task in ids for alias in (OLD, NEW))

    original_dir = args.project
    comparison_files = [original_dir / name for name in (
        "common_task_cells.csv", "decomposition.csv", "crossfit_attempt_splits.csv",
        "crossfit_attempt_splits_summary.csv", "table_sample_flow.csv")]
    before_hashes = {path.name: digest(path) for path in comparison_files}
    saved_cells = {row["task_id"]: row for row in read_csv(comparison_files[0])}
    assert set(saved_cells) == set(ids)
    cell_max_error = max(abs(float(saved_cells[row["task_id"]][key]) - value)
                         for row in cell_rows for key, value in row.items() if key != "task_id")
    assert cell_max_error < 1e-12
    point, eligible = accounting(success, cost, human)
    point.update({"common_support_success_change": float(success[:, 1].mean() - success[:, 0].mean()),
                  "old_deployed_tasks": int(eligible[:, 0].sum()),
                  "new_deployed_tasks": int(eligible[:, 1].sum()),
                  "entrant_tasks": int((eligible[:, 1] & ~eligible[:, 0]).sum()),
                  "exit_tasks": int((eligible[:, 0] & ~eligible[:, 1]).sum())})
    saved_point = next(row for row in read_csv(comparison_files[1])
                       if float(row["developer_wage"]) == WAGE)
    point_errors = {key: abs(value - float(saved_point[
        "deployment_composition" if key == "composition" else
        "deployment_share_change" if key == "eligibility_share_change" else key]))
                    for key, value in point.items()}
    assert max(point_errors.values()) < 1e-12
    saved_flow = read_csv(comparison_files[4])
    assert all(all(str(item[key]) == saved[key] for key in item)
               for item, saved in zip(flow, saved_flow)) and len(flow) == len(saved_flow)

    rng = np.random.default_rng(SEED)
    draws = []
    for repetition in range(REPS):
        training_q = np.zeros((2, len(ids), 2))
        training_c = np.zeros_like(training_q)
        training_n = np.zeros_like(training_q)
        for j, a, array in attempts:
            order = rng.permutation(len(array))
            cut = len(array)//2
            for side, indices in enumerate((order[:cut], order[cut:])):
                training_n[side, j, a] = len(indices)
                training_q[side, j, a] = array[indices, 0].mean()
                training_c[side, j, a] = array[indices, 1].mean()
        for rule in ("raw", "laplace"):
            folds = []
            for side in (0, 1):
                signal = training_q[side]
                if rule == "laplace":
                    signal = (signal*training_n[side] + 1)/(training_n[side] + 2)
                result, _ = accounting(signal, training_c[side], human,
                                       training_q[1-side])
                folds.append(result)
            draws.append({"repetition": repetition, "belief_rule": rule,
                          "developer_wage": WAGE,
                          **{key: (folds[0][key] + folds[1][key])/2 for key in OUTCOMES}})
    with (args.output / "independent_split_draws_200.csv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(draws[0]))
        writer.writeheader(); writer.writerows(draws)
    saved_draws = {(int(row["repetition"]), row["belief_rule"]): row
                   for row in read_csv(comparison_files[2])
                   if float(row["developer_wage"]) == WAGE}
    assert len(saved_draws) == len(draws) == 4000
    max_draw_error = max(abs(row[key] - float(saved_draws[
        (row["repetition"], row["belief_rule"])][key]))
                         for row in draws for key in OUTCOMES)
    assert max_draw_error < 1e-12
    means = {rule: {key: float(np.mean([row[key] for row in draws if row["belief_rule"] == rule]))
                    for key in OUTCOMES} for rule in ("raw", "laplace")}
    saved_summary = {(row["belief_rule"], row["outcome"]): row
                     for row in read_csv(comparison_files[3])
                     if float(row["developer_wage"]) == WAGE}
    max_mean_error = max(abs(value - float(saved_summary[(rule, key)]["mean"]))
                         for rule, values in means.items() for key, value in values.items())
    assert max_mean_error < 1e-12
    assert means["raw"]["composition"] < 0 < means["laplace"]["composition"]
    assert all(means[rule]["selected_success_change"] > 0 for rule in means)
    assert digest(args.raw) == SHA
    assert all(digest(original_dir / name) == value for name, value in before_hashes.items())
    receipt = {
        "status": "PASS", "date": "2026-10-21", "runtime_seconds": time.monotonic() - start,
        "project_path": args.project.name,
        "input": {"path": args.raw.name, "sha256": SHA,
                  "bytes": args.raw.stat().st_size, "rows": len(rows)},
        "runtime": {"executable": Path(sys.executable).name, "python": platform.python_version(),
                    "numpy": np.__version__, "dependencies": ["Python standard library", "numpy"]},
        "script_sha256": digest(Path(__file__)),
        "independence": "Direct JSONL parsing and own array implementation; no original analysis code imported or executed. Same pinned sample, seed, sorted-cell/input-row ordering and split design deliberately retained.",
        "sample_flow": flow, "common_tasks": len(ids), "common_attempts": len(common),
        "cell_attempt_range": [min(len(arr) for _, _, arr in attempts), max(len(arr) for _, _, arr in attempts)],
        "wage_200_point": point, "point_max_abs_error_vs_saved": max(point_errors.values()),
        "all_common_cell_max_abs_error_vs_saved": cell_max_error,
        "crossfit": {"repetitions": REPS, "seed": SEED, "wage": WAGE,
                     "split_design": "Complementary halves inside every task/configuration; reverse halves; average both folds; same stream for raw/Laplace",
                     "means": means, "matched_saved_draw_rows": len(draws),
                     "matched_draw_fields": len(draws)*len(OUTCOMES),
                     "max_abs_draw_error": max_draw_error, "max_abs_mean_error": max_mean_error,
                     "raw_composition_negative_laplace_composition_positive": True},
        "comparison_file_hashes": before_hashes,
        "source_and_original_outputs_unchanged": True, "network_used": False,
        "limits": ["Focal METR point decomposition and wage200 half-split audit only.",
                   "No new confidence intervals, specifications, data collection or cost reconstruction.",
                   "Task/attempt bootstrap intervals, other wages, BRIDGE and GPT-5 not independently reproduced in this check.",
                   "Partition percentiles are not sampling confidence intervals; eligibility is stipulated, not observed adoption.",
                   "Raw reproduction does not establish novelty, causal effects or journal readiness."]}
    (args.output / "RAW_REPRODUCTION_RECEIPT.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({key: receipt[key] for key in
                      ("status", "runtime_seconds", "common_tasks", "common_attempts", "wage_200_point", "crossfit")}, indent=2))


if __name__ == "__main__":
    main()
