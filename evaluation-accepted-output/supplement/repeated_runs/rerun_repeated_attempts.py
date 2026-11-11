#!/usr/bin/env python
"""Re-run the repeated-attempt quantities (Section 6, Appendix E, Lemma 2 figure).

This driver imports the unmodified analysis module ``phase2_accepted_output.py``
(same directory) and calls the same functions, with the
same seeds and draw counts, as the original runner.
It differs from that runner in three ways, all outside the numbers compared:

1. it reads the pinned METR files from a path given on the command line and
   writes only to this directory;
2. it does not write the row-level roster and panel CSVs, which copy the
   third-party raw rows;
3. it skips the growth-model "passage" tables, which need
   a separate module and are not used in the paper.

It then compares every regenerated value with the saved source outputs
(reference_outputs/) and adds two descriptive checks on the cost columns
that the paper needs (share of runs with positive recorded cost).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

import numpy as np
import pandas as pd

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from phase2_accepted_output import (  # noqa: E402
    beta_binomial_holdout, build_four_attempt_panel, dependence_moments,
    exact_order_test, exchangeable_union_bounds, holm_adjust, load_runs,
    retry_curve, within_cell_resource_slope,
)

SEED = 20260825
BOOTSTRAPS = 2000
SAVED = HERE / "reference_outputs"
OUT = HERE / "outputs"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def pseudo_group_control(four: pd.DataFrame) -> pd.DataFrame:
    """Verbatim logic of the runner's pseudo_group_control (same seed)."""
    rng = np.random.default_rng(SEED + 11)
    rows = []
    source = four.copy()
    for (alias, scaffold), block in source.groupby(["alias", "scaffold"], dropna=False):
        values = block.sort_values(["cell_id", "attempt_index"]).copy()
        shuffled = rng.permutation(values["score_binarized"].to_numpy())
        n = len(shuffled) // 4
        if n == 0:
            continue
        for j in range(n):
            for k in range(4):
                rows.append({"cell_id": f"pseudo||{alias}||{scaffold}||{j}",
                             "attempt_index": k + 1, "score_binarized": int(shuffled[4 * j + k])})
    pseudo = pd.DataFrame(rows)
    y = pseudo.pivot(index="cell_id", columns="attempt_index", values="score_binarized")
    p1 = float(y[1].mean())
    out = []
    for k in range(1, 5):
        union = float(y.loc[:, :k].max(axis=1).mean())
        iid = 1 - (1 - p1) ** k
        out.append({"attempts_allowed": k, "pseudo_cells": len(y),
                    "pseudo_union": union, "pooled_iid_union": iid,
                    "pseudo_union_minus_iid": union - iid,
                    "negative_control": "TASK_IDENTITY_BROKEN_WITHIN_ALIAS_SCAFFOLD"})
    return pd.DataFrame(out)


def compare(name: str, new: pd.DataFrame, log: list[str]) -> None:
    old = pd.read_csv(SAVED / name)
    new.to_csv(OUT / name, index=False)
    new = pd.read_csv(OUT / name)
    if list(old.columns) != list(new.columns) or len(old) != len(new):
        log.append(f"SHAPE DIFFERS  {name}")
        return
    worst = 0.0
    for col in old.columns:
        if pd.api.types.is_numeric_dtype(old[col]) and pd.api.types.is_numeric_dtype(new[col]):
            a = old[col].to_numpy(float)
            b = new[col].to_numpy(float)
            both_nan = np.isnan(a) & np.isnan(b)
            both_inf = np.isinf(a) & np.isinf(b) & (np.sign(a) == np.sign(b))
            diff = np.where(both_nan | both_inf, 0.0, np.abs(a - b))
            worst = max(worst, float(np.nanmax(diff)))
        elif not old[col].astype(str).equals(new[col].astype(str)):
            log.append(f"TEXT DIFFERS   {name}:{col}")
    same_bytes = sha(SAVED / name) == sha(OUT / name)
    log.append(f"{'IDENTICAL BYTES' if same_bytes else 'max |diff| = %.3g' % worst}  {name}")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--v11", required=True, type=Path)
    parser.add_argument("--v10", required=True, type=Path)
    args = parser.parse_args()
    OUT.mkdir(exist_ok=True)
    log: list[str] = []
    log.append(f"input v1.1 sha256 {sha(args.v11)}")
    log.append(f"input v1.0 sha256 {sha(args.v10)}")
    log.append(f"numpy {np.__version__} pandas {pd.__version__}")

    v11 = load_runs(args.v11, source_version="V1_1")
    v10 = load_runs(args.v10, source_version="V1_0")
    four11 = build_four_attempt_panel(v11)
    four10 = build_four_attempt_panel(v10)

    curve11 = retry_curve(four11, draws=BOOTSTRAPS, seed=SEED)
    curve10 = retry_curve(four10, draws=1000, seed=SEED + 1)
    order11 = pd.DataFrame([exact_order_test(four11)])
    order10 = pd.DataFrame([exact_order_test(four10)])
    dep11 = dependence_moments(four11)
    dep10 = dependence_moments(four10)
    beta11 = beta_binomial_holdout(four11)

    pboot = float(curve11.loc[curve11["attempts_allowed"].eq(4), "all_fail_excess_boot_p_two_sided"].iloc[0])
    pvals = [pboot, float(order11["exact_upper_tail_p"].iloc[0]), pboot]
    adjusted = holm_adjust(pvals)
    dependence_tests = pd.DataFrame({
        "diagnostic": ["union_minus_iid", "conditional_order_clustering", "all_fail_excess"],
        "raw_p": pvals, "holm_adjusted_p": adjusted,
        "material_effect": [
            abs(float(curve11.iloc[3]["union_minus_iid"])),
            float(order11.iloc[0]["observed_adjacent_equal"] - order11.iloc[0]["conditional_null_mean"]),
            float(curve11.iloc[3]["all_fail_excess"]),
        ],
    })
    row4 = curve11.iloc[3]
    dependence_tests["independent_parallelism_materially_weakened"] = bool(
        (row4["all_fail_excess"] >= .05 or row4["effective_attempt_ratio"] <= .75)
        and dependence_tests["holm_adjusted_p"].min() < .05
    )

    p = float(four11.loc[four11["attempt_index"].eq(1), "score_binarized"].mean())
    rho = float(dep11["failure_correlation"].mean())
    bounds = pd.DataFrame([
        {"nominal_attempts": k, "first_attempt_success": p,
         "mean_pairwise_failure_correlation": rho,
         "paley_zygmund_union_lower": exchangeable_union_bounds(k, p, max(0.0, rho))[0],
         "union_upper": exchangeable_union_bounds(k, p, max(0.0, rho))[1],
         "status": "MOMENT_BOUND_UNDER_EXCHANGEABLE_COMMON_P_RHO"}
        for k in range(1, 9)
    ])

    for name, frame in {
        "phase2_retry_curve_v1_1.csv": curve11,
        "phase2_retry_curve_v1_0.csv": curve10,
        "phase2_order_test_v1_1.csv": order11,
        "phase2_order_test_v1_0.csv": order10,
        "phase2_failure_dependence_v1_1.csv": dep11,
        "phase2_failure_dependence_v1_0.csv": dep10,
        "phase2_dependence_tests.csv": dependence_tests,
        "phase2_exchangeable_union_bounds.csv": bounds,
        "phase2_beta_binomial_holdout.csv": beta11,
        "phase2_pseudo_group_control.csv": pseudo_group_control(four11),
        "phase2_within_cell_resource_slope.csv": within_cell_resource_slope(v11, draws=BOOTSTRAPS, seed=SEED),
    }.items():
        compare(name, frame, log)

    # Within-cell assigned-budget variation (the runner's source_audit logic).
    for frame in (v11, v10):
        ai = frame.loc[frame["is_ai_agent"]]
        varying = ai.groupby(["task_id", "alias", "scaffold"], dropna=False)["time_limit"].nunique(dropna=True)
        log.append(f"{frame['source_version'].iloc[0]}: cells with more than one distinct time_limit = {int(varying.gt(1).sum())}")

    # Overlap between the two four-attempt panels.
    log.append("overlap of four-attempt panels: run IDs %d, task IDs %d, task families %d" % (
        len(set(four11["run_id"]) & set(four10["run_id"])),
        len(set(four11["task_id"]) & set(four10["task_id"])),
        len(set(four11["task_family"]) & set(four10["task_family"])),
    ))

    # Added descriptive checks on the cost columns (not in the source runner).
    cost = four11["generation_cost"]
    log.append("four-attempt panel v1.1: runs %d, cost not null %.4f, cost > 0 %.4f, cost == 0 %.4f" % (
        len(four11), cost.notna().mean(), cost.gt(0).mean(), cost.eq(0).mean()))
    by_alias = four11.assign(pos=cost.gt(0)).groupby("alias")["pos"].agg(["size", "mean"])
    log.append("aliases in panel: %d; aliases with any positive recorded cost: %d" % (
        len(by_alias), int(by_alias["mean"].gt(0).sum())))
    by_alias.rename(columns={"size": "runs_in_panel", "mean": "share_cost_positive"}).to_csv(
        OUT / "added_cost_coverage_by_alias.csv")
    cells_pos = four11.assign(pos=cost.gt(0)).groupby("cell_id")["pos"].all()
    log.append("cells whose four runs all have positive recorded cost: %d of %d" % (
        int(cells_pos.sum()), len(cells_pos)))

    summary = {
        "four_attempt_cells": int(four11["cell_id"].nunique()),
        "first_attempt_success": float(row4["first_attempt_success"]),
        "four_attempt_union": float(row4["observed_union_success"]),
        "four_attempt_iid_union": float(row4["pooled_iid_union"]),
        "all_fail_excess": float(row4["all_fail_excess"]),
        "effective_attempts_at_four": float(row4["effective_independent_attempts"]),
        "effective_attempt_ratio": float(row4["effective_attempt_ratio"]),
        "mean_pairwise_failure_correlation": rho,
        "order_test_p": float(order11["exact_upper_tail_p"].iloc[0]),
        "beta_binomial_holdout_relative_improvement": float(beta11["relative_improvement"].iloc[0]),
    }
    saved = json.loads((SAVED / "phase2_results_summary.json").read_text())
    for key, value in summary.items():
        log.append(f"summary {key}: rerun {value!r} saved {saved[key]!r} "
                   f"{'MATCH' if np.isclose(value, saved[key], rtol=0, atol=1e-12) else 'DIFFERS'}")
    (OUT / "rerun_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    text = "\n".join(log) + "\n"
    (OUT / "RERUN_COMPARISON.txt").write_text(text)
    print(text)


if __name__ == "__main__":
    main()
