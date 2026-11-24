"""Real-time output-per-hour vintage reconstruction."""

from __future__ import annotations

from pathlib import Path
import re

import numpy as np
import pandas as pd

from src.additive_growth import compare_predictive_performance


VINTAGE_PATTERN = re.compile(r"OPH(?P<yy>\d{2})Q(?P<quarter>[1-4])$")


def _two_digit_year(value: int) -> int:
    return 1900 + value if value >= 80 else 2000 + value


def load_oph_quarterly_vintages(path: str | Path) -> pd.DataFrame:
    """Load Philadelphia Fed columns as a period-by-vintage numeric matrix."""

    raw = pd.read_excel(path, sheet_name="OPH")
    if raw.columns[0] != "DATE":
        raise ValueError("unexpected OPH observation-date column")
    observation_labels = raw["DATE"].astype(str).str.replace(":", "", regex=False)
    observations = pd.PeriodIndex(observation_labels, freq="Q")
    columns = []
    keep = []
    for column in raw.columns[1:]:
        match = VINTAGE_PATTERN.fullmatch(str(column))
        if not match:
            continue
        columns.append(
            pd.Period(
                year=_two_digit_year(int(match.group("yy"))),
                quarter=int(match.group("quarter")),
                freq="Q",
            )
        )
        keep.append(column)
    result = raw[keep].apply(pd.to_numeric, errors="coerce")
    result.index = observations
    result.columns = pd.PeriodIndex(columns, freq="Q", name="vintage")
    result = result.loc[:, result.notna().any(axis=0)]
    if result.shape[1] < 40:
        raise ValueError("fewer than 40 OPH vintages found")
    return result


def annual_series_for_vintage(
    vintages: pd.DataFrame,
    vintage: pd.Period,
    *,
    require_complete_year: bool = True,
) -> pd.Series:
    """Convert one vintage's quarterly index levels to annual averages."""

    quarterly = vintages[vintage].dropna().sort_index()
    if quarterly.empty:
        raise ValueError("vintage has no observations")
    frame = pd.DataFrame({"value": quarterly, "year": quarterly.index.year})
    grouped = frame.groupby("year")["value"]
    annual = grouped.mean()
    if require_complete_year:
        counts = grouped.size()
        annual = annual[counts.eq(4)]
    # Do not let an analyst use observations dated after the information vintage.
    annual = annual[annual.index <= vintage.year]
    annual.name = str(vintage)
    if len(annual) < 30:
        raise ValueError("vintage has fewer than 30 complete annual observations")
    return annual


def revision_diagnostics(vintages: pd.DataFrame) -> pd.DataFrame:
    """Quantify revisions over the common complete-year sample of adjacent vintages."""

    rows = []
    previous_vintage = None
    previous = None
    for vintage in vintages.columns:
        current = annual_series_for_vintage(vintages, vintage)
        if previous is not None:
            common = previous.index.intersection(current.index)
            log_revision = np.log(current.loc[common]) - np.log(previous.loc[common])
            rows.append(
                {
                    "previous_vintage": str(previous_vintage),
                    "vintage": str(vintage),
                    "common_years": int(len(common)),
                    "new_complete_years": int(len(current.index.difference(previous.index))),
                    "revision_rms_log_points": float(np.sqrt(np.mean(log_revision**2))),
                    "revision_max_abs_log_points": float(log_revision.abs().max()),
                }
            )
        previous_vintage = vintage
        previous = current
    return pd.DataFrame(rows)


def vintage_model_path(
    vintages: pd.DataFrame,
    *,
    horizon: int = 10,
) -> pd.DataFrame:
    """Re-estimate the additive/geometric comparison inside every information set."""

    rows = []
    for vintage in vintages.columns:
        series = annual_series_for_vintage(vintages, vintage)
        if len(series) <= horizon + 8:
            continue
        result = compare_predictive_performance(series, horizon=horizon)
        rows.append(
            {
                "vintage": str(vintage),
                "latest_complete_year": int(series.index.max()),
                "n_annual_observations": int(len(series)),
                "log_bayes_factor_A_vs_G": result.cumulative_log_bayes_factor,
                "posterior_weight_additive": result.posterior_weight_additive,
                "additive_rmse": result.additive_rmse,
                "geometric_rmse": result.geometric_rmse,
                "rmse_ratio_A_over_G": result.additive_rmse / result.geometric_rmse,
            }
        )
    path = pd.DataFrame(rows)
    path["log_bf_change"] = path["log_bayes_factor_A_vs_G"].diff()
    path["additive_score_selected"] = path["log_bayes_factor_A_vs_G"] > 0
    path["selection_reversal"] = path["additive_score_selected"].ne(
        path["additive_score_selected"].shift(1)
    )
    if not path.empty:
        path.loc[path.index[0], "selection_reversal"] = False
    return path
