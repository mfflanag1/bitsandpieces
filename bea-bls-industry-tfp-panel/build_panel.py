"""Build the spliced BEA-BLS industry TFP panel, 1963-2024 (63 industries).

    python -I -B build_panel.py RAW_DIR [--reference DIR]

RAW_DIR holds the three BEA workbooks fetched by data/fetch.py.  Steps, all done
by the unmodified functions in src/ (copied from the source repository):

0. Rebuild Tornqvist TFP growth from the official 1997-2024 account's
   components and compare it with the published Integrated TFP Index.  This
   validates the construction applied to the historical workbook.
1. Rebuild TFP growth from the experimental 1963-2016 historical sheet, compare
   it with the official account over 1998-2016 (pre-registered gate: median
   correlation >= 0.70, >= 80% of industries above 0.50, median absolute mean
   drift <= 0.005 log points a year), and if the gate passes chain it backwards
   onto the official index at 1997.  Nominal gross output and value added are
   ratio-linked at 1997.
2. The same for the 37 industries the 1947-1963 sheet reports under current
   names (secondary panel, 1947-2024).

Writes panel/*.csv and checks/*.  With --reference, also compares the result with
the source repository's spliced_tfp_panel_1963_2024.csv and
spliced_domar_weights_1963_2024.csv.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from src.sectoral_additivity import (  # noqa: E402
    _read_wide_sheet,
    aggregate_log_growth,
    domar_weights,
    load_current_klems,
)
from src.sectoral_extensions import (  # noqa: E402
    build_spliced_klems,
    concatenate_growth_panels,
    current_tfp_growth_from_components,
    historical_boundary_agreement,
    historical_nominal_panels,
    historical_tfp_growth,
    load_historical_underlying,
    overlap_diagnostics,
)

LINK_YEAR = 1997
CURRENT = "production_1997_2024.xlsx"
HISTORICAL = "underlying_1947_2016.xlsx"


def tidy(panel) -> pd.DataFrame:
    """Long format: one row per industry and year."""
    weights = domar_weights(panel)
    frames = {
        "tfp_index": panel.tfp,
        "gross_output_musd": panel.gross_output,
        "value_added_musd": panel.value_added,
        "domar_weight": weights,
    }
    long = None
    for name, frame in frames.items():
        part = frame.stack().rename(name).reset_index()
        part.columns = ["industry", "year", name]
        long = part if long is None else long.merge(part, on=["industry", "year"])
    long["year"] = long["year"].astype(int)
    return long.sort_values(["industry", "year"]).reset_index(drop=True)


def aggregate(panel) -> pd.DataFrame:
    growth, _ = aggregate_log_growth(panel)
    frame = growth.rename("aggregate_log_growth").reset_index()
    frame.columns = ["year", "aggregate_log_growth"]
    # Chained at 1 in the first year; the scorer in additive-growth-replication is
    # scale-invariant, but the original scorer is not (see README).
    frame["aggregate_index_first_year_1"] = np.exp(frame["aggregate_log_growth"].fillna(0).cumsum())
    return frame


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("raw_dir", type=Path)
    parser.add_argument("--reference", type=Path)
    args = parser.parse_args()
    (ROOT / "panel").mkdir(exist_ok=True)
    (ROOT / "checks").mkdir(exist_ok=True)
    current_path, historical_path = args.raw_dir / CURRENT, args.raw_dir / HISTORICAL

    current = load_current_klems(current_path)
    published = np.log(current.tfp).diff(axis=1)
    rebuilt = current_tfp_growth_from_components(current_path, _read_wide_sheet)
    shared = rebuilt.index.intersection(current.tfp.index)
    error = (rebuilt.loc[shared] - published.loc[shared]).iloc[:, 1:]
    validation = pd.DataFrame(
        {
            "rms_reconstruction_error": np.sqrt((error**2).mean(axis=1)),
            "max_abs_reconstruction_error": error.abs().max(axis=1),
        }
    ).reset_index()

    late = load_historical_underlying(historical_path, "1963-2016")
    historical_growth = historical_tfp_growth(late)
    diagnostics = overlap_diagnostics(historical_growth, published)
    if not diagnostics.gate_pass:
        raise SystemExit("splice gate failed; no panel written")
    go, va = historical_nominal_panels(late)
    long_panel = build_spliced_klems(current, historical_growth, go, va, link_year=LINK_YEAR)

    early = load_historical_underlying(historical_path, "1947-1963")
    boundary = historical_boundary_agreement(early, late, boundary_year=1963)
    early_growth = historical_tfp_growth(early)
    matched = early_growth.index.intersection(historical_growth.index)
    deep_growth = concatenate_growth_panels(early_growth.loc[matched], historical_growth.loc[matched])
    early_go, early_va = historical_nominal_panels(early)
    deep_panel = build_spliced_klems(
        current,
        deep_growth,
        concatenate_growth_panels(early_go.loc[matched], go.loc[matched]),
        concatenate_growth_panels(early_va.loc[matched], va.loc[matched]),
        link_year=LINK_YEAR,
    )

    tidy(long_panel).to_csv(ROOT / "panel" / "industry_tfp_1963_2024.csv", index=False, float_format="%.10g")
    tidy(deep_panel).to_csv(
        ROOT / "panel" / "industry_tfp_1947_2024_37industries.csv", index=False, float_format="%.10g"
    )
    aggregate(long_panel).to_csv(ROOT / "panel" / "aggregate_tfp_1963_2024.csv", index=False, float_format="%.10g")
    validation.to_csv(ROOT / "checks" / "tornqvist_validation.csv", index=False)
    diagnostics.industry.to_csv(ROOT / "checks" / "splice_overlap_diagnostics.csv", index=False)

    checks = {
        "inputs_sha256": {
            name: hashlib.sha256((args.raw_dir / name).read_bytes()).hexdigest()
            for name in (CURRENT, HISTORICAL)
        },
        "tornqvist_validation_rms": float(np.sqrt((error**2).to_numpy().mean())),
        "tornqvist_validation_max": float(error.abs().to_numpy().max()),
        "overlap_median_correlation": diagnostics.median_correlation,
        "overlap_share_correlation_above_0_50": diagnostics.share_correlation_above,
        "overlap_median_abs_drift": diagnostics.median_abs_mean_drift,
        "splice_gate_pass": diagnostics.gate_pass,
        "boundary_1963_max_relative_deviation": float(boundary["max_relative_deviation"]),
        "main_panel": {
            "industries": int(long_panel.tfp.shape[0]),
            "years": [int(long_panel.tfp.columns.min()), int(long_panel.tfp.columns.max())],
            "complete": bool(long_panel.tfp.notna().all().all()),
            "levels_from_1997_equal_official": bool(
                np.allclose(long_panel.tfp.loc[:, LINK_YEAR:], current.tfp.loc[long_panel.tfp.index, LINK_YEAR:])
            ),
            "domar_weights_sum_range": [
                float(domar_weights(long_panel).sum().min()),
                float(domar_weights(long_panel).sum().max()),
            ],
        },
        "deep_panel": {
            "industries": int(deep_panel.tfp.shape[0]),
            "years": [int(deep_panel.tfp.columns.min()), int(deep_panel.tfp.columns.max())],
        },
    }
    if args.reference:
        ref_tfp = pd.read_csv(args.reference / "spliced_tfp_panel_1963_2024.csv", index_col=0).T
        ref_w = pd.read_csv(args.reference / "spliced_domar_weights_1963_2024.csv", index_col=0).T
        ref_tfp.columns = ref_tfp.columns.astype(int)
        ref_w.columns = ref_w.columns.astype(int)
        checks["reference_max_abs_diff"] = {
            "tfp_index": float((long_panel.tfp - ref_tfp.loc[long_panel.tfp.index]).abs().to_numpy().max()),
            "domar_weight": float(
                (domar_weights(long_panel) - ref_w.loc[long_panel.tfp.index]).abs().to_numpy().max()
            ),
        }
    (ROOT / "checks" / "build_checks.json").write_text(json.dumps(checks, indent=2) + "\n")
    print(json.dumps(checks, indent=2))


if __name__ == "__main__":
    main()
