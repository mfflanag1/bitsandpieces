"""Real-time output per hour: 111 Philadelphia Fed vintages, original and fixed scorer.

    python -B scripts/run_oph.py OPH_XLSX [--processes 12]

OPH_XLSX is OPHQvQd.xlsx (see data/fetch_inputs.py); only vintages 1998Q4-2026Q2
are used.  Levels are the published index levels (about 20-150), as in the
original run.  For each scorer mode ("absolute" = original module, "relative" =
scale fix) one origin panel is built at a training floor of 20, and the
expanding (floor 30, the headline), floor-20 and rolling-10/20/30 paths are read
off it by filtering, as in the original robustness run.  Writes
results/oph_paths_<mode>.csv and results/oph_summary.json.  The "absolute"
headline must reproduce the original: final -90.38, 23/111 additive, geometric
durable from 2005Q1.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from src.additive_growth import compare_predictive_performance, compare_recursive_performance  # noqa: E402
from src.real_time_productivity import annual_series_for_vintage, load_oph_quarterly_vintages  # noqa: E402
from src.recursive_vintages import path_from_panel, selection_runs, vintage_origin_panel  # noqa: E402

LAST_VINTAGE = pd.Period("2026Q2", freq="Q")
LOCKED = float(np.log(9.0) / 0.25)
OUT = ROOT / "results"
VARIANTS = {
    "expanding_min30": dict(min_train_observations=30),
    "expanding_min20": dict(min_train_observations=20),
    "rolling10": dict(min_train_observations=30, window=10),
    "rolling20": dict(min_train_observations=30, window=20),
    "rolling30": dict(min_train_observations=30, window=30),
}


def describe(path: pd.DataFrame) -> dict:
    runs = selection_runs(path)
    last = runs.iloc[-1]
    bf = path["log_bf_recursive"]
    return {
        "n_vintages": int(len(path)),
        "final_log_bf": float(bf.iloc[-1]),
        "n_additive_raw_cutoff": int((bf > 0).sum()),
        "n_posterior_weight_above_half": int((bf > LOCKED).sum()),
        "n_reversals": int(len(runs) - 1),
        "durable_model": str(last["selected_model"]),
        "durable_from": str(last["start_vintage"]),
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("oph", type=Path)
    parser.add_argument("--processes", type=int, default=12)
    args = parser.parse_args()
    OUT.mkdir(exist_ok=True)
    vintages = load_oph_quarterly_vintages(args.oph)
    vintages = vintages.loc[:, vintages.columns <= LAST_VINTAGE]
    assert vintages.shape[1] == 111, vintages.shape
    summary = {}
    for mode in ("absolute", "relative"):
        options = {"prior": mode}
        panel = vintage_origin_panel(
            vintages, min_train_observations=20, processes=args.processes, scorer_options=options
        )
        panel.to_csv(OUT / f"oph_origin_panel_{mode}.csv.gz", index=False, float_format="%.8g")
        paths = None
        summary[mode] = {}
        for name, kwargs in VARIANTS.items():
            path = path_from_panel(panel, **kwargs)
            summary[mode][name] = describe(path)
            column = path[["vintage", "log_bf_recursive"]].rename(columns={"log_bf_recursive": name})
            paths = column if paths is None else paths.merge(column, on="vintage", how="outer")
        # Whole-vintage plug-in on the headline origins (parameter look-ahead).
        fitted = []
        for v in vintages.columns:
            origins = panel.loc[
                (panel["vintage"] == str(v)) & (panel["n_history_observations"] >= 30), "origin_year"
            ]
            scores = compare_predictive_performance(
                annual_series_for_vintage(vintages, v), horizon=10, **options
            ).scores
            fitted.append(float(scores.loc[scores["origin_year"].isin(origins), "log_bayes_increment"].sum()))
        paths["vintage_fitted_matched"] = fitted
        paths.to_csv(OUT / f"oph_paths_{mode}.csv", index=False, float_format="%.6f")
        final = panel[(panel["vintage"] == str(LAST_VINTAGE)) & (panel["n_history_observations"] >= 30)]
        worst = final.loc[final["log_bayes_increment"].idxmin()]
        summary[mode]["final_vintage_worst_origin"] = {
            "origin_year": int(worst["origin_year"]),
            "increment": float(worst["log_bayes_increment"]),
        }
        summary[mode]["median_lookahead_gain"] = float(
            np.median(np.array(fitted) - paths["expanding_min30"].to_numpy())
        )
        print(mode, json.dumps(summary[mode], indent=1), flush=True)

    series = annual_series_for_vintage(vintages, LAST_VINTAGE)
    probes = {}
    for name, factor, options in [
        ("absolute_div100", 0.01, {"prior": "absolute"}),
        ("relative_div100", 0.01, {}),
        ("relative_x100", 100.0, {}),
        ("relative_drift_sd_2.5", 1.0, {"drift_prior_sd": 2.5}),
        ("relative_drift_sd_25", 1.0, {"drift_prior_sd": 25.0}),
    ]:
        probes[name] = compare_recursive_performance(
            series * factor, horizon=10, min_train_observations=30, **options
        ).cumulative_log_bayes_factor
    summary["final_vintage_probes"] = probes
    summary["final_vintage_first_level"] = float(series.iloc[0])
    (OUT / "oph_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(probes, indent=1))


if __name__ == "__main__":
    main()
