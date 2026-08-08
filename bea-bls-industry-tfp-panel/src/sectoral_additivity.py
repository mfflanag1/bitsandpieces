"""Industry origins and aggregation of additive productivity growth.

The module turns the BEA--BLS integrated production-account workbook into a
reproducible industry panel and constructs Domar-weighted aggregate TFP paths.
It deliberately separates observed-weight aggregation from a fixed-weight
counterfactual so that changes in composition are not mistaken for an
industry-level productivity law.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import re

import numpy as np
import pandas as pd

from src.additive_growth import compare_predictive_performance


@dataclass(frozen=True)
class SectoralKlems:
    """Aligned annual industry panels from the integrated KLEMS workbook."""

    tfp: pd.DataFrame
    gross_output: pd.DataFrame
    value_added: pd.DataFrame


def _read_wide_sheet(path: str | Path, sheet_name: str) -> pd.DataFrame:
    raw = pd.read_excel(path, sheet_name=sheet_name, header=1)
    raw = raw.rename(columns={raw.columns[0]: "industry"})
    raw["industry"] = raw["industry"].astype("string").str.strip()
    years = [column for column in raw.columns[1:] if str(column).isdigit()]
    result = raw.loc[raw["industry"].notna(), ["industry", *years]].copy()
    result[years] = result[years].apply(pd.to_numeric, errors="coerce")
    result = result[result[years].notna().all(axis=1)]
    if result["industry"].duplicated().any():
        raise ValueError(f"duplicate industries in sheet {sheet_name}")
    result = result.set_index("industry")
    result.columns = pd.Index([int(year) for year in years], name="year")
    return result.sort_index().sort_index(axis=1)


def load_current_klems(path: str | Path) -> SectoralKlems:
    """Load and strictly align the 1997--2024 integrated production account."""

    tfp = _read_wide_sheet(path, "Integrated TFP Index")
    gross_output = _read_wide_sheet(path, "Gross Output")
    value_added = _read_wide_sheet(path, "Value Added")
    industries = tfp.index.intersection(gross_output.index).intersection(
        value_added.index
    )
    years = tfp.columns.intersection(gross_output.columns).intersection(
        value_added.columns
    )
    if len(industries) < 15 or len(years) < 20:
        raise ValueError("KLEMS panel is too small for the locked feasibility gate")
    panels = [frame.loc[industries, years] for frame in (tfp, gross_output, value_added)]
    if any((frame <= 0).any().any() for frame in panels):
        raise ValueError("TFP and nominal KLEMS panels must be strictly positive")
    return SectoralKlems(*panels)


def common_index_base_years(
    panel: pd.DataFrame, *, relative_tolerance: float = 1e-10
) -> list[int]:
    """Return years in which every cross-sectional index is effectively equal.

    A common base year signals separately normalized within-unit indices. Such
    paths support growth comparisons, but their cross-sectional levels cannot
    identify a convergence-denominator exercise.
    """

    if relative_tolerance < 0:
        raise ValueError("relative_tolerance must be nonnegative")
    years = []
    for year in panel.columns:
        values = pd.to_numeric(panel[year], errors="coerce").dropna()
        if len(values) < 2:
            continue
        scale = max(abs(float(values.mean())), 1.0)
        if float(values.max() - values.min()) <= relative_tolerance * scale:
            years.append(int(year))
    return years


def load_industry_naics_map(path: str | Path) -> pd.DataFrame:
    """Load production-account industry names, codes, and NAICS definitions."""

    frame = pd.read_excel(path, sheet_name="NAICS codes", header=2)
    frame = frame.rename(
        columns={
            "Descriptions": "industry",
            "Production Account Codes": "production_code",
            "2017 NAICS codes": "naics_definition",
        }
    )
    required = {"industry", "production_code", "naics_definition"}
    if not required.issubset(frame.columns):
        raise ValueError(f"NAICS map missing columns: {required - set(frame.columns)}")
    frame = frame[list(required)].dropna(subset=["industry", "production_code"])
    frame["industry"] = frame["industry"].astype(str).str.strip()
    frame["production_code"] = frame["production_code"].astype(str).str.strip()
    frame["naics_definition"] = frame["naics_definition"].astype(str).str.strip()
    if frame["industry"].duplicated().any():
        raise ValueError("duplicate industry descriptions in NAICS map")
    return frame.reset_index(drop=True)


def _naics_prefixes(definition: str) -> set[str]:
    """Reduce a production-account NAICS definition to matchable prefixes."""

    prefixes: set[str] = set()
    for token in re.findall(r"\d{2,4}(?:-\d{2,4})?", str(definition)):
        if "-" not in token:
            prefixes.add(token[:3])
            continue
        start_text, end_text = token.split("-", maxsplit=1)
        if len(start_text) == len(end_text) and len(start_text) <= 3:
            prefixes.update(str(value) for value in range(int(start_text), int(end_text) + 1))
        else:
            # Four-digit ranges collapse to their common three-digit OEWS cell.
            prefixes.add(start_text[:3])
            prefixes.add(end_text[:3])
    return prefixes


def aggregate_exposure_to_production_account(
    exposure: pd.DataFrame,
    industry_map: pd.DataFrame,
    *,
    exposure_column: str = "dv_rating_beta",
    employment_column: str = "published_detailed_employment",
) -> pd.DataFrame:
    """Employment-weight three-digit NAICS exposure to production industries.

    The concordance is many-to-many for composite production-account industries.
    Exposure is aggregated with predetermined 2021 OEWS detailed employment. The
    output is descriptive because the concordance and exposure are generated data.
    """

    required_exposure = {"naics", exposure_column, employment_column}
    if not required_exposure.issubset(exposure.columns):
        raise ValueError(
            f"exposure missing columns: {required_exposure - set(exposure.columns)}"
        )
    required_map = {"industry", "production_code", "naics_definition"}
    if not required_map.issubset(industry_map.columns):
        raise ValueError(
            f"industry map missing columns: {required_map - set(industry_map.columns)}"
        )
    cells = exposure.copy()
    cells["naics"] = cells["naics"].astype(str).str.replace(r"\.0$", "", regex=True).str.zfill(3)
    cells[exposure_column] = pd.to_numeric(cells[exposure_column], errors="coerce")
    cells[employment_column] = pd.to_numeric(cells[employment_column], errors="coerce")
    cells = cells.dropna(subset=[exposure_column, employment_column])
    cells = cells[cells[employment_column] > 0]

    rows: list[dict[str, float | int | str]] = []
    for mapping in industry_map.itertuples(index=False):
        prefixes = _naics_prefixes(mapping.naics_definition)
        matched = cells[cells["naics"].map(lambda value: any(value.startswith(p) for p in prefixes))]
        if matched.empty:
            continue
        weights = matched[employment_column]
        rows.append(
            {
                "industry": mapping.industry,
                "production_code": mapping.production_code,
                "naics_definition": mapping.naics_definition,
                "matched_naics_cells": len(matched),
                "matched_employment": float(weights.sum()),
                exposure_column: float(np.average(matched[exposure_column], weights=weights)),
            }
        )
    return pd.DataFrame(rows)


def domar_weights(klems: SectoralKlems) -> pd.DataFrame:
    """Return gross-output-to-aggregate-value-added weights by industry and year."""

    aggregate_value_added = klems.value_added.sum(axis=0)
    weights = klems.gross_output.div(aggregate_value_added, axis=1)
    weights.index.name = "industry"
    return weights


def aggregate_log_growth(
    klems: SectoralKlems,
    *,
    fixed_weight_year: int | None = None,
) -> tuple[pd.Series, pd.DataFrame]:
    """Construct Domar-weighted aggregate TFP growth and industry contributions.

    Industry log TFP growth from ``t-1`` to ``t`` is weighted by the average of
    the adjacent-year Domar weights. With ``fixed_weight_year`` the same
    cross-section of weights is used in every year.
    """

    log_growth = np.log(klems.tfp).diff(axis=1)
    weights = domar_weights(klems)
    if fixed_weight_year is None:
        effective = 0.5 * (weights + weights.shift(1, axis=1))
    else:
        if fixed_weight_year not in weights.columns:
            raise ValueError("fixed_weight_year is not in the KLEMS panel")
        effective = pd.DataFrame(
            np.repeat(
                weights[[fixed_weight_year]].to_numpy(), len(weights.columns), axis=1
            ),
            index=weights.index,
            columns=weights.columns,
        )
    contributions = effective * log_growth
    aggregate = contributions.sum(axis=0, min_count=1)
    aggregate.name = "aggregate_tfp_log_growth"
    return aggregate, contributions


def chain_log_growth(log_growth: pd.Series, *, base: float = 100.0) -> pd.Series:
    """Chain a log-growth path, allowing the first observation to be missing."""

    growth = pd.Series(log_growth, dtype=float).sort_index()
    if len(growth) < 2 or growth.iloc[1:].isna().any():
        raise ValueError("a complete post-base growth path is required")
    result = pd.Series(index=growth.index, dtype=float, name="tfp_index")
    result.iloc[0] = base
    result.iloc[1:] = base * np.exp(growth.iloc[1:].cumsum())
    return result


def sector_model_atlas(
    klems: SectoralKlems,
    *,
    horizon: int = 5,
) -> pd.DataFrame:
    """Compare additive and geometric forecasts for every KLEMS industry."""

    rows: list[dict[str, float | int | str]] = []
    for industry, values in klems.tfp.iterrows():
        series = pd.Series(values.to_numpy(), index=values.index, name=industry)
        result = compare_predictive_performance(series, horizon=horizon)
        rows.append(
            {
                "industry": industry,
                "start_year": int(series.index.min()),
                "end_year": int(series.index.max()),
                "n_years": int(series.notna().sum()),
                "horizon": horizon,
                "log_bayes_factor_A_vs_G": result.cumulative_log_bayes_factor,
                "additive_rmse": result.additive_rmse,
                "geometric_rmse": result.geometric_rmse,
                "rmse_ratio_A_over_G": result.additive_rmse
                / result.geometric_rmse,
                "additive_selected_score": result.cumulative_log_bayes_factor > 0,
                "additive_selected_rmse": result.additive_rmse
                < result.geometric_rmse,
            }
        )
    return pd.DataFrame(rows).sort_values(
        "log_bayes_factor_A_vs_G", ascending=False
    )


def aggregate_model_comparison(
    klems: SectoralKlems,
    *,
    horizon: int = 5,
    fixed_weight_year: int | None = None,
) -> dict[str, float | int]:
    """Compare models for an observed- or fixed-weight aggregate path."""

    growth, _ = aggregate_log_growth(klems, fixed_weight_year=fixed_weight_year)
    index = chain_log_growth(growth)
    result = compare_predictive_performance(index, horizon=horizon)
    return {
        "fixed_weight_year": fixed_weight_year or 0,
        "horizon": horizon,
        "log_bayes_factor_A_vs_G": result.cumulative_log_bayes_factor,
        "additive_rmse": result.additive_rmse,
        "geometric_rmse": result.geometric_rmse,
        "rmse_ratio_A_over_G": result.additive_rmse / result.geometric_rmse,
    }


def leave_one_out_influence(
    klems: SectoralKlems,
    *,
    horizon: int = 5,
) -> pd.DataFrame:
    """Measure each industry's influence on the aggregate model comparison."""

    aggregate_growth, contributions = aggregate_log_growth(klems)
    baseline = aggregate_model_comparison(klems, horizon=horizon)
    rows = []
    for industry in contributions.index:
        counterfactual = chain_log_growth(aggregate_growth - contributions.loc[industry])
        result = compare_predictive_performance(counterfactual, horizon=horizon)
        rows.append(
            {
                "industry": industry,
                "baseline_log_bf": baseline["log_bayes_factor_A_vs_G"],
                "leave_out_log_bf": result.cumulative_log_bayes_factor,
                "influence_on_log_bf": baseline["log_bayes_factor_A_vs_G"]
                - result.cumulative_log_bayes_factor,
                "mean_abs_growth_contribution": float(
                    contributions.loc[industry].abs().mean()
                ),
            }
        )
    return pd.DataFrame(rows).sort_values("influence_on_log_bf", ascending=False)
