"""Real-time Fernald TFP: 96 vintages, strict recursion, original and fixed scorer.

    python -B scripts/run_fernald.py PANEL_CSV [--processes 12]

PANEL_CSV is g1_tfp_vintages.csv as written by data/fernald/parse.py
(sha256 9a2350ae...736ab9).  Level = exp(log_level / 100), so 1999Q4 = 1, exactly
as in the registered G1 run.  For each scorer mode ("absolute" = original
module, "relative" = scale fix) it computes, per vintage,

  R  recursive log BF on the vintage's own data (h = 10, min train 30)
  L  the same on the 2025-03-07 data restricted to the vintage's quarters
  D  = L - R
  F  whole-vintage plug-in on R's origins, P = F - R
  rolling-20 counterparts of R, L, D

and writes results/fernald_vintages_<mode>.csv and results/fernald_summary.json.
The "absolute" run must reproduce the registered table (R_final 15.090).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from src.additive_growth import compare_predictive_performance, compare_recursive_performance  # noqa: E402
from src.real_time_productivity import annual_series_for_vintage  # noqa: E402
from src.recursive_vintages import path_from_panel, vintage_origin_panel  # noqa: E402

PANEL_SHA = "9a2350aeb5f33380a1ef8bd2de36366c3214578e4c99b23208514f6d64736ab9"
LATEST = pd.Period("2025-03-07", freq="D")
LOCKED = float(np.log(9.0) / 0.25)  # 8.789: posterior weight 0.5 at prior 0.10, tempering 0.25
OUT = ROOT / "results"


def load_wide(path: Path) -> pd.DataFrame:
    assert hashlib.sha256(path.read_bytes()).hexdigest() == PANEL_SHA, "panel hash"
    long = pd.read_csv(path)
    long["level"] = np.exp(long["log_level"] / 100.0)
    wide = long.pivot(index="quarter", columns="vintage", values="level")
    wide.index = pd.PeriodIndex(wide.index, freq="Q")
    wide.columns = pd.PeriodIndex(wide.columns, freq="D", name="vintage")
    return wide.sort_index().sort_index(axis=1)


def latest_on_support(wide: pd.DataFrame) -> pd.DataFrame:
    latest = wide[LATEST]
    out = wide.copy()
    for v in wide.columns:
        out[v] = latest.where(wide[v].notna())
    return out


def table_for(wide, latest_wide, options, processes):
    panel_v = vintage_origin_panel(wide, processes=processes, scorer_options=options)
    panel_l = vintage_origin_panel(latest_wide, processes=processes, scorer_options=options)
    exp_v = path_from_panel(panel_v).set_index("vintage")
    exp_l = path_from_panel(panel_l).set_index("vintage")
    roll_v = path_from_panel(panel_v, window=20).set_index("vintage")
    roll_l = path_from_panel(panel_l, window=20).set_index("vintage")
    rows = []
    for v in wide.columns:
        label = str(v)
        origins = panel_v.loc[panel_v["vintage"] == label, "origin_year"]
        fitted = compare_predictive_performance(
            annual_series_for_vintage(wide, v), horizon=10, **options
        ).scores
        rows.append(
            {
                "vintage": label,
                "n_origins": int(exp_v.loc[label, "n_origins"]),
                "R": exp_v.loc[label, "log_bf_recursive"],
                "L": exp_l.loc[label, "log_bf_recursive"],
                "F": float(fitted.loc[fitted["origin_year"].isin(origins), "log_bayes_increment"].sum()),
                "R_roll20": roll_v.loc[label, "log_bf_recursive"],
                "L_roll20": roll_l.loc[label, "log_bf_recursive"],
            }
        )
    table = pd.DataFrame(rows)
    table["D"] = table["L"] - table["R"]
    table["P"] = table["F"] - table["R"]
    table["D_roll20"] = table["L_roll20"] - table["R_roll20"]
    return table, panel_v


def summarise(table: pd.DataFrame) -> dict:
    R, D = table["R"], table["D"]
    return {
        "n_vintages": int(len(table)),
        "R_final": float(R.iloc[-1]),
        "R_min": float(R.min()),
        "R_max": float(R.max()),
        "n_R_positive_raw_cutoff": int((R > 0).sum()),
        "n_posterior_weight_above_half": int((R > LOCKED).sum()),
        "median_absD": float(D.abs().median()),
        "max_absD": float(D.abs().max()),
        "n_sign_R_ne_sign_L": int((np.sign(R) != np.sign(table["L"])).sum()),
        "n_P_negative": int((table["P"] < 0).sum()),
        "roll20_R_final": float(table["R_roll20"].iloc[-1]),
        "roll20_n_R_positive": int((table["R_roll20"] > 0).sum()),
        "roll20_n_posterior_weight_above_half": int((table["R_roll20"] > LOCKED).sum()),
    }


def final_vintage_probes(wide: pd.DataFrame) -> dict:
    """Scale and prior-width probes on the final vintage only."""
    series = annual_series_for_vintage(wide, LATEST)
    probes = {}
    for name, factor, options in [
        ("absolute_x1", 1.0, {"prior": "absolute"}),
        ("absolute_x100", 100.0, {"prior": "absolute"}),
        ("relative_x1", 1.0, {}),
        ("relative_x100", 100.0, {}),
        ("relative_drift_sd_2.5", 1.0, {"drift_prior_sd": 2.5}),
        ("relative_drift_sd_25", 1.0, {"drift_prior_sd": 25.0}),
    ]:
        result = compare_recursive_performance(
            series * factor, horizon=10, min_train_observations=30, **options
        )
        probes[name] = result.cumulative_log_bayes_factor
    return probes


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("panel", type=Path)
    parser.add_argument("--processes", type=int, default=12)
    args = parser.parse_args()
    OUT.mkdir(exist_ok=True)
    wide = load_wide(args.panel)
    latest_wide = latest_on_support(wide)
    assert wide.shape[1] == 96
    summary = {"panel_sha256": PANEL_SHA, "posterior_threshold": LOCKED}
    for mode in ("absolute", "relative"):
        table, panel_v = table_for(wide, latest_wide, {"prior": mode}, args.processes)
        table.to_csv(OUT / f"fernald_vintages_{mode}.csv", index=False, float_format="%.6f")
        summary[mode] = summarise(table)
        if mode == "absolute":  # registered check: about 25% of origins
            summary[mode]["share_origins_additive_drift_sd_at_lower_bound"] = float(
                (panel_v["additive_sigma_trend"] <= np.exp(-13.8) * 1.01).mean()
            )
        print(mode, json.dumps(summary[mode], indent=1), flush=True)
    summary["final_vintage_probes"] = final_vintage_probes(wide)
    (OUT / "fernald_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary["final_vintage_probes"], indent=1))


if __name__ == "__main__":
    main()
