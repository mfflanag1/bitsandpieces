#!/usr/bin/env python
"""Figure 1 (verification frontier) on a grid extended from v <= 0.25 to v <= 0.30.

Same sample, same shipped build_task_cells / summarize_policies / make_frontier_figure;
only the grid changes (0 to 0.30 in steps of 0.005, 61 points instead of 51).
Checks: (a) the first 51 points equal the shipped verification_frontier.csv;
(b) the plug-in curve equals the shipped joint_workflow_frontier.csv at salvage 0
over the whole 0-0.30 grid. Writes only into ./results_fig1/.
"""
from __future__ import annotations

import argparse
import importlib.util
import sys
from pathlib import Path

import numpy as np
import pandas as pd

HERE = Path(__file__).resolve().parent
SHIPPED = HERE.parent / "cost_routing"  # routing module and its results/
sys.path.insert(0, str(SHIPPED))
spec = importlib.util.spec_from_file_location(
    "routing", SHIPPED / "63_metr_accepted_output_routing.py")
routing = importlib.util.module_from_spec(spec)
spec.loader.exec_module(routing)
OUT = HERE / "results_fig1"


def frontier(sample: pd.DataFrame, grid: np.ndarray) -> pd.DataFrame:
    rows = []
    for share in grid:  # body identical to routing.verification_frontier
        cells = routing.build_task_cells(sample, verification_share=float(share))
        summary = routing.summarize_policies(cells)
        selected = summary[
            summary["weighting"].eq("equal_task_weight")
            & summary["policy"].isin(("perfect_outcome_information", "human_benchmark_only",
                                      "repeated_task_plugin", "repeated_task_lcb90"))
        ].copy()
        selected["verification_share"] = share
        attempt = summary[summary["weighting"].eq("equal_task_weight")
                          & summary["policy"].eq("deploy_all_then_fallback")].copy()
        attempt["verification_share"] = share
        rows.append(pd.concat([selected, attempt]))
    return pd.concat(rows, ignore_index=True)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--runs", type=Path, required=True)
    args = ap.parse_args()
    OUT.mkdir(exist_ok=True)
    runs, _, _ = routing.load_runs(args.runs)
    sample = routing.analysis_sample(runs)
    grid = np.round(np.linspace(0, 0.30, 61), 10)
    fr = frontier(sample, grid)
    fr.to_csv(OUT / "verification_frontier_v030.csv", index=False)

    four = fr[fr.policy.ne("deploy_all_then_fallback")]
    shipped = pd.read_csv(SHIPPED / "results" / "verification_frontier.csv")
    a = four[four.verification_share <= 0.25 + 1e-9].reset_index(drop=True)
    b = shipped.reset_index(drop=True)
    check_a = (len(a) == len(b)
               and (a[["alias", "policy"]].values == b[["alias", "policy"]].values).all()
               and np.allclose(a.verification_share, b.verification_share, atol=1e-12)
               and np.abs(a.saving_share.values - b.saving_share.values).max())
    joint = pd.read_csv(SHIPPED / "results" / "joint_workflow_frontier.csv")
    j0 = joint[joint.failed_work_salvage.eq(0)].copy()
    plug = four[four.policy.eq("repeated_task_plugin")]
    m = plug.merge(j0.assign(verification_share=j0.verification_share.round(10)),
                   on=["alias", "verification_share"], suffixes=("", "_joint"))
    lines = [
        f"grid points: {len(grid)} (0 to 0.30 step 0.005)",
        f"(a) first 51 points vs shipped verification_frontier.csv: rows {len(a)} vs {len(b)}; "
        f"max |saving difference| = {check_a}",
        f"(b) plug-in curve vs shipped joint_workflow_frontier.csv at salvage 0: {len(m)} matched points; "
        f"max |saving difference| = {np.abs(m.saving_share - m.saving_share_joint).max():.3e}",
        "",
        "saving (%) at selected v:",
    ]
    piv = fr.pivot_table(index=["alias", "verification_share"], columns="policy", values="saving_share")
    for v in (0.0, 0.20, 0.24, 0.25, 0.27, 0.28, 0.30):
        for alias in ("GPT-4 0314", "o1-preview"):
            r = piv.loc[(alias, round(v, 10))]
            lines.append(f"  v={v:.2f} {alias:>10}: " + " ".join(
                f"{k}={100 * r[k]:+.2f}" for k in piv.columns))
    plug_o1 = piv.loc["o1-preview"]["repeated_task_plugin"]
    pos = plug_o1[plug_o1 > 0]
    lines.append(f"o1-preview plug-in saving positive at every grid point up to {pos.index.max():.3f}: "
                 f"{bool((plug_o1 > 0).all())}")
    (OUT / "FIG1_V030_OUTPUT.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))

    routing.OUT = OUT  # figure only; same plotting code as shipped
    routing.make_frontier_figure(four)


if __name__ == "__main__":
    main()
