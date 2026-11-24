"""Re-test the "sample-dependent" sectoral additivity claim under the scale fix.

    python -B scripts/run_sectoral.py PANEL_CSV DEEP_PANEL_CSV

PANEL_CSV is industry_tfp_1963_2024.csv and DEEP_PANEL_CSV is
industry_tfp_1947_2024_37industries.csv from ../bea-bls-industry-tfp-panel.

The original claim (source repository, output/sectoral_additivity_extensions):
the Domar-weighted aggregate gives log BF(A,G) +8.83 on 1997-2024 but -4.77 on
the spliced 1963-2024 panel, under every weighting scheme.  That run chained the
aggregate at 100 (src/sectoral_additivity.py, chain_log_growth) and scored it
with the original, scale-dependent scorer at h = 5 (whole-sample plug-in, no
recursion).  This script recomputes every cell with the original scorer at base
100 (must reproduce), the original scorer at base 1, and the fixed scorer
(base-free), and the per-industry atlas (BEA indices, 2017 = 100) both ways.
Writes results/sectoral_retest.csv, results/sectoral_atlas.csv and
results/sectoral_summary.json.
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

from src.additive_growth import compare_predictive_performance  # noqa: E402

HORIZON = 5
OUT = ROOT / "results"


def wide(long: pd.DataFrame, column: str) -> pd.DataFrame:
    return long.pivot(index="industry", columns="year", values=column).sort_index(axis=1)


def schemes(weights: pd.DataFrame) -> dict[str, pd.DataFrame]:
    first, last = int(weights.columns.min()), int(weights.columns.max())
    broadcast = lambda col: pd.DataFrame(  # noqa: E731
        np.repeat(col.to_numpy()[:, None], weights.shape[1], axis=1),
        index=weights.index, columns=weights.columns,
    )
    out = {
        "observed": 0.5 * (weights + weights.shift(1, axis=1)),
        "mean_weights": broadcast(weights.mean(axis=1)),
        f"fixed_{first}": broadcast(weights[first]),
    }
    if first != 1997:
        out["fixed_1997"] = broadcast(weights[1997])
    out[f"fixed_{last}"] = broadcast(weights[last])
    return out


def chain(growth: pd.Series, base: float) -> pd.Series:
    index = pd.Series(base, index=growth.index, dtype=float)
    index.iloc[1:] = base * np.exp(growth.iloc[1:].cumsum())
    return index


def score(index: pd.Series, mode: str) -> float:
    return compare_predictive_performance(
        index, horizon=HORIZON, prior=mode
    ).cumulative_log_bayes_factor


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("panel", type=Path)
    parser.add_argument("deep_panel", type=Path)
    args = parser.parse_args()
    OUT.mkdir(exist_ok=True)
    long = pd.read_csv(args.panel)
    tfp, weights = wide(long, "tfp_index"), wide(long, "domar_weight")
    panels = {
        "current_1997_2024": (tfp.loc[:, 1997:], weights.loc[:, 1997:]),
        "spliced_1963_2024": (tfp, weights),
    }
    deep = pd.read_csv(args.deep_panel)
    panels["deep_1947_2024_37ind"] = (wide(deep, "tfp_index"), wide(deep, "domar_weight"))

    rows = []
    for panel_name, (levels, w) in panels.items():
        growth = np.log(levels).diff(axis=1)
        chosen = schemes(w) if panel_name != "deep_1947_2024_37ind" else {"observed": schemes(w)["observed"]}
        for scheme, effective in chosen.items():
            aggregate = (effective * growth).sum(axis=0, min_count=1)
            rows.append(
                {
                    "panel": panel_name,
                    "weighting": scheme,
                    "original_scorer_base100": score(chain(aggregate, 100.0), "absolute"),
                    "original_scorer_base1": score(chain(aggregate, 1.0), "absolute"),
                    "fixed_scorer": score(chain(aggregate, 100.0), "relative"),
                    "fixed_scorer_base1_check": score(chain(aggregate, 1.0), "relative"),
                }
            )
            print(rows[-1], flush=True)
    table = pd.DataFrame(rows)
    table.to_csv(OUT / "sectoral_retest.csv", index=False, float_format="%.4f")

    atlas = []
    for industry, values in tfp.iterrows():
        series = pd.Series(values.to_numpy(), index=values.index)
        atlas.append(
            {
                "industry": industry,
                "original_scorer_2017_100": score(series, "absolute"),
                "fixed_scorer": score(series, "relative"),
            }
        )
    atlas = pd.DataFrame(atlas)
    atlas.to_csv(OUT / "sectoral_atlas.csv", index=False, float_format="%.4f")
    summary = {
        "horizon": HORIZON,
        "atlas_share_additive_original": float((atlas["original_scorer_2017_100"] > 0).mean()),
        "atlas_share_additive_fixed": float((atlas["fixed_scorer"] > 0).mean()),
        "atlas_n_sign_changes": int(
            (np.sign(atlas["original_scorer_2017_100"]) != np.sign(atlas["fixed_scorer"])).sum()
        ),
        "max_abs_fixed_base100_minus_base1": float(
            (table["fixed_scorer"] - table["fixed_scorer_base1_check"]).abs().max()
        ),
    }
    (OUT / "sectoral_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
