#!/usr/bin/env python
"""Accepted-output saving with verification cost set to 24% of human cost.

Reproduces the v = 0.24 row of Table 3. The script imports the unmodified
routing module
(63_metr_accepted_output_routing.py, same directory) and calls its own functions:

    build_task_cells(sample, verification_share=q)   # reoptimized policies
    summarize_policies(cells)                         # equal-task cost ratios
    bootstrap_primary(cells)                          # 5,000 task-cluster draws

for q in {0.00, 0.20, 0.24}. q = 0.00 and q = 0.20 are run only to confirm
that this call path returns the figures of the earlier analysis
(Table 2 ratios; 3.86% and -0.02% at q = 0.20). Nothing in the module is
changed; no parameter other than verification_share is set.

It also reads the q = 0.24 row of the shipped verification_frontier.csv and
joint_workflow_frontier.csv (the source grids already contain q = 0.24) and
checks that the direct call agrees with them.

One descriptive fact about the input is recorded as well: the ratio of the
release's human_cost field to human baseline hours in the analysis sample.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
from pathlib import Path

import numpy as np
import pandas as pd

HERE = Path(__file__).resolve().parent
SHIPPED = HERE

spec = importlib.util.spec_from_file_location(
    "accepted_output_routing", SHIPPED / "63_metr_accepted_output_routing.py"
)
import sys  # noqa: E402

sys.path.insert(0, str(SHIPPED))
analysis = importlib.util.module_from_spec(spec)
spec.loader.exec_module(analysis)

REPORT = (
    "deploy_all_then_fallback",
    "human_benchmark_only",
    "perfect_outcome_information",
    "repeated_task_plugin",
    "repeated_task_lcb90",
)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--runs", required=True, type=Path)
    args = parser.parse_args()

    runs, digest, _ = analysis.load_runs(args.runs)
    sample = analysis.analysis_sample(runs)

    rows = []
    for q in (0.0, 0.20, 0.24):
        cells = analysis.build_task_cells(sample, verification_share=q)
        summary = analysis.summarize_policies(cells)
        summary = summary[summary["weighting"].eq("equal_task_weight")]
        _, intervals = analysis.bootstrap_primary(cells)
        for alias in sorted(summary["alias"].unique()):
            for policy in REPORT:
                point = summary[summary["alias"].eq(alias) & summary["policy"].eq(policy)].iloc[0]
                ci = intervals[intervals["alias"].eq(alias) & intervals["policy"].eq(policy)].iloc[0]
                routed = None
                if policy == "repeated_task_plugin":
                    routed = float(cells.loc[cells["alias"].eq(alias), "repeated_route_share"].mean())
                rows.append({
                    "verification_share": q,
                    "alias": alias,
                    "policy": policy,
                    "cost_ratio": float(point["cost_ratio"]),
                    "saving_share": float(point["saving_share"]),
                    "cost_ratio_boot_low": float(ci["low"]),
                    "cost_ratio_boot_high": float(ci["high"]),
                    "saving_boot_low": 1 - float(ci["high"]),
                    "saving_boot_high": 1 - float(ci["low"]),
                    "mean_share_of_runs_routed_to_ai": routed,
                })
    out = pd.DataFrame(rows)
    out.to_csv(HERE / "results" / "verification_24_results.csv", index=False)

    lines = [f"input sha256 {digest}", f"analysis rows {len(sample)}",
             f"numpy {np.__version__} pandas {pd.__version__}",
             f"seed {analysis.SEED} bootstraps {analysis.BOOTSTRAPS}", ""]

    # Consistency with the shipped grids.
    frontier = pd.read_csv(SHIPPED / "results" / "verification_frontier.csv")
    joint = pd.read_csv(SHIPPED / "results" / "joint_workflow_frontier.csv")
    worst = 0.0
    for q in (0.20, 0.24):
        for alias in sorted(out["alias"].unique()):
            direct = out[np.isclose(out["verification_share"], q) & out["alias"].eq(alias)
                         & out["policy"].eq("repeated_task_plugin")]["saving_share"].iloc[0]
            grid = frontier[np.isclose(frontier["verification_share"], q) & frontier["alias"].eq(alias)
                            & frontier["policy"].eq("repeated_task_plugin")]["saving_share"].iloc[0]
            jgrid = joint[np.isclose(joint["verification_share"], q) & joint["alias"].eq(alias)
                          & np.isclose(joint["failed_work_salvage"], 0.0)]["saving_share"].iloc[0]
            worst = max(worst, abs(direct - grid), abs(direct - jgrid))
            lines.append(f"q={q:.2f} {alias}: direct call {direct:.10f}; shipped verification grid "
                         f"{grid:.10f}; shipped joint grid (salvage 0) {jgrid:.10f}")
    lines.append(f"max |direct - shipped grid| = {worst:.3g}")
    lines.append("")

    # Earlier figures that the q = 0 and q = 0.20 calls must return.
    expected = {
        (0.0, "GPT-4 0314", "repeated_task_plugin"): 0.9955843009,
        (0.0, "o1-preview", "repeated_task_plugin"): 0.9289362606,
        (0.0, "GPT-4 0314", "deploy_all_then_fallback"): 1.0804529142,
        (0.0, "o1-preview", "deploy_all_then_fallback"): 0.9890481189,
    }
    for (q, alias, policy), value in expected.items():
        got = out[np.isclose(out["verification_share"], q) & out["alias"].eq(alias)
                  & out["policy"].eq(policy)]["cost_ratio"].iloc[0]
        lines.append(f"check q={q:.2f} {alias} {policy}: {got:.10f} vs verify_release.py constant "
                     f"{value:.10f} {'MATCH' if abs(got - value) < 1e-6 else 'DIFFERS'}")
    lines.append("")

    view = out[out["policy"].isin(("repeated_task_plugin", "repeated_task_lcb90",
                                   "perfect_outcome_information", "deploy_all_then_fallback"))]
    lines.append(view.to_string(index=False, float_format=lambda x: f"{x:.6f}"))
    lines.append("")

    hourly = sample["human_cost"] / (sample["human_minutes"] / 60.0)
    lines.append("human_cost / human baseline hours in the analysis sample: "
                 f"min {hourly.min():.6f} max {hourly.max():.6f} (dollars per hour)")
    text = "\n".join(lines) + "\n"
    (HERE / "results" / "VERIFICATION_24_OUTPUT.txt").write_text(text)
    (HERE / "results" / "verification_24_summary.json").write_text(json.dumps({
        "input_sha256": digest,
        "repeated_task_plugin": {
            f"{q:.2f}": {
                alias: {
                    "saving_share": float(out[np.isclose(out["verification_share"], q) & out["alias"].eq(alias)
                                              & out["policy"].eq("repeated_task_plugin")]["saving_share"].iloc[0]),
                    "saving_boot_low": float(out[np.isclose(out["verification_share"], q) & out["alias"].eq(alias)
                                                 & out["policy"].eq("repeated_task_plugin")]["saving_boot_low"].iloc[0]),
                    "saving_boot_high": float(out[np.isclose(out["verification_share"], q) & out["alias"].eq(alias)
                                                  & out["policy"].eq("repeated_task_plugin")]["saving_boot_high"].iloc[0]),
                }
                for alias in sorted(out["alias"].unique())
            }
            for q in (0.0, 0.20, 0.24)
        },
    }, indent=2) + "\n")
    print(text)


if __name__ == "__main__":
    main()
