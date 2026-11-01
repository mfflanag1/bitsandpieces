#!/usr/bin/env python
"""Explain how expanding PWT country coverage changes convergence estimates.

The fixed-sample robustness check establishes that composition matters.  This
script identifies the mechanism with an exact pooled-OLS accounting: each beta
is split into within-core, within-entrant, and between-group covariance terms.
It also archives group moments and entrant-country leave-one-out influence.
"""

from __future__ import annotations

from pathlib import Path
import sys

import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from src.convergence_denominator import (  # noqa: E402
    bridge_pwt_levels,
    common_country_sample,
    decompose_endpoints,
    denominator_decomposition,
    grouped_slope_decomposition,
    ols_slope,
)
from src.data_loader import load_penn_world_tables  # noqa: E402

OUT = ROOT / "output" / "convergence_composition_mechanism"
TABLES = ROOT / "papers" / "convergence_denominator" / "tables"
OUT.mkdir(parents=True, exist_ok=True)
TABLES.mkdir(parents=True, exist_ok=True)

WINDOWS = [(1979, 1999), (1999, 2019)]
OUTCOMES = [
    "actual_log_growth",
    "denominator_log_growth",
    "residual_log_growth",
]
SPECS = [
    ("PWT production", "tfp", "tfp_cross"),
    ("PWT welfare", "tfp_welfare", "tfp_welfare_cross"),
]


def beta(values: pd.DataFrame, outcome: str) -> float:
    if len(values) < 4:
        return np.nan
    return ols_slope(values[outcome], values["log_initial_level"])[0]


pwt = load_penn_world_tables()
country_rows: list[pd.DataFrame] = []
moment_rows: list[dict] = []
component_rows: list[pd.DataFrame] = []
gap_rows: list[dict] = []
influence_rows: list[dict] = []

for dataset, time_series, cross_section in SPECS:
    core = common_country_sample(
        pwt,
        [1959, 1979, 1999, 2019],
        columns=[time_series, cross_section],
    )
    for start, end in WINDOWS:
        bridged = bridge_pwt_levels(
            pwt,
            start,
            time_series_column=time_series,
            cross_section_column=cross_section,
            output_column="level",
        )
        countries, full_stats = denominator_decomposition(
            bridged, start, end, level_column="level"
        )
        countries["sample_group"] = np.where(
            countries["country"].isin(core), "fixed core", "coverage entrant"
        )
        countries["dataset"] = dataset
        countries["start_year"] = start
        countries["end_year"] = end
        countries["annual_absolute_increment"] = (
            countries["final_level"] - countries["initial_level"]
        ) / (end - start)
        countries["initial_level_quartile"] = pd.qcut(
            countries["initial_level"], 4, labels=[1, 2, 3, 4]
        ).astype(int)
        country_rows.append(countries)

        core_values = countries[countries["sample_group"].eq("fixed core")]
        entrant_values = countries[
            countries["sample_group"].eq("coverage entrant")
        ]
        endpoint_columns = ["country", "initial_level", "final_level"]
        _, core_stats = decompose_endpoints(
            core_values[endpoint_columns],
            years=end - start,
            start_year=start,
            end_year=end,
        )
        _, entrant_stats = decompose_endpoints(
            entrant_values[endpoint_columns],
            years=end - start,
            start_year=start,
            end_year=end,
        )
        stats_key = {
            "actual_log_growth": "actual_beta",
            "denominator_log_growth": "denominator_beta",
            "residual_log_growth": "residual_beta",
        }

        for group, values in countries.groupby("sample_group", sort=True):
            moment_rows.append(
                {
                    "dataset": dataset,
                    "start_year": start,
                    "end_year": end,
                    "sample_group": group,
                    "countries": len(values),
                    "mean_initial_level": values["initial_level"].mean(),
                    "median_initial_level": values["initial_level"].median(),
                    "mean_absolute_increment": values[
                        "annual_absolute_increment"
                    ].mean(),
                    "share_negative_increment": values[
                        "annual_absolute_increment"
                    ].lt(0).mean(),
                    "share_bottom_initial_quartile": values[
                        "initial_level_quartile"
                    ].eq(1).mean(),
                    **{f"{outcome}_beta": beta(values, outcome) for outcome in OUTCOMES},
                }
            )

        for outcome in OUTCOMES:
            components, stats = grouped_slope_decomposition(
                countries,
                outcome_column=outcome,
                x_column="log_initial_level",
                group_column="sample_group",
            )
            components.insert(0, "outcome", outcome)
            components.insert(0, "end_year", end)
            components.insert(0, "start_year", start)
            components.insert(0, "dataset", dataset)
            component_rows.append(components)

            between = components.loc[
                components["channel"].eq("between"), "beta_contribution"
            ].sum()
            key = stats_key[outcome]
            gap_rows.append(
                {
                    "dataset": dataset,
                    "start_year": start,
                    "end_year": end,
                    "outcome": outcome,
                    "full_countries": len(countries),
                    "core_countries": len(core_values),
                    "entrant_countries": len(entrant_values),
                    "full_beta": stats["pooled_slope"],
                    "core_beta_full_benchmark": beta(core_values, outcome),
                    "entrant_beta_full_benchmark": beta(entrant_values, outcome),
                    "core_beta_rebenchmarked": core_stats[key],
                    "entrant_beta_rebenchmarked": entrant_stats[key],
                    "full_minus_core_rebenchmarked_beta": stats["pooled_slope"]
                    - core_stats[key],
                    "between_group_beta_contribution": between,
                    "identity_error": stats["identity_error"],
                }
            )

        entrants = countries[countries["sample_group"].eq("coverage entrant")]
        for omitted in entrants["country"]:
            _, omitted_stats = decompose_endpoints(
                countries.loc[countries["country"].ne(omitted), endpoint_columns],
                years=end - start,
                start_year=start,
                end_year=end,
            )
            influence_rows.append(
                {
                    "dataset": dataset,
                    "start_year": start,
                    "end_year": end,
                    "omitted_country": omitted,
                    "actual_beta_change": omitted_stats["actual_beta"]
                    - full_stats["actual_beta"],
                    "denominator_beta_change": omitted_stats["denominator_beta"]
                    - full_stats["denominator_beta"],
                    "residual_beta_change": omitted_stats["residual_beta"]
                    - full_stats["residual_beta"],
                }
            )

countries_all = pd.concat(country_rows, ignore_index=True)
moments = pd.DataFrame(moment_rows)
components_all = pd.concat(component_rows, ignore_index=True)
gaps = pd.DataFrame(gap_rows)
influence = pd.DataFrame(influence_rows)

countries_all.to_csv(OUT / "country_membership_panel.csv", index=False)
moments.to_csv(OUT / "group_moments.csv", index=False)
components_all.to_csv(OUT / "exact_slope_components.csv", index=False)
gaps.to_csv(OUT / "composition_gaps.csv", index=False)
influence.to_csv(OUT / "entrant_leave_one_out.csv", index=False)

# Group-specific slopes differ from additive pooled-OLS contributions.
# Rebenchmarked core slopes answer a different fixed-sample question.
residual = gaps[gaps["outcome"].eq("residual_log_growth")]
lines = [
    r"\noindent\textit{Panel A. Within-group residual slopes under the pooled benchmark}\\[2pt]",
    r"\begin{tabular}{llrrrr}",
    r"\toprule",
    r"Dataset & Period & Entrants & Full $\beta^R$ & Core slope & Entrant slope \\",
    r"\midrule",
]
for row in residual.itertuples():
    lines.append(
        f"{row.dataset} & {row.start_year}--{row.end_year} & {row.entrant_countries:d} & "
        f"{row.full_beta:.4f} & {row.core_beta_full_benchmark:.4f} & "
        f"{row.entrant_beta_full_benchmark:.4f} \\\\"
    )
lines.extend([
    r"\bottomrule",
    r"\end{tabular}",
    "",
    r"\medskip",
    r"\noindent\textit{Panel B. Exact contributions to the pooled residual slope}\\[2pt]",
    r"\begin{tabular}{llrrrr}",
    r"\toprule",
    r"Dataset & Period & Core within & Entrant within & Between & Sum $=\beta^R$ \\",
    r"\midrule",
])
for row in residual.itertuples():
    parts = components_all[
        components_all["dataset"].eq(row.dataset)
        & components_all["start_year"].eq(row.start_year)
        & components_all["end_year"].eq(row.end_year)
        & components_all["outcome"].eq("residual_log_growth")
    ]
    def contribution(group: str, channel: str) -> float:
        match = parts[parts["group"].eq(group) & parts["channel"].eq(channel)]
        if len(match) != 1:
            raise AssertionError(f"Expected one {group}/{channel} component")
        return float(match["beta_contribution"].iloc[0])

    core_within = contribution("fixed core", "within")
    entrant_within = contribution("coverage entrant", "within")
    between = float(parts.loc[parts["channel"].eq("between"), "beta_contribution"].sum())
    total = core_within + entrant_within + between
    if abs(total - row.full_beta) > 1e-10:
        raise AssertionError(f"Pooled-OLS identity failed for {row.dataset} {row.start_year}")
    lines.append(
        f"{row.dataset} & {row.start_year}--{row.end_year} & "
        f"{core_within:.4f} & {entrant_within:.4f} & {between:.4f} & {total:.4f} \\\\"
    )
lines.extend([r"\bottomrule", r"\end{tabular}"])
(TABLES / "composition_mechanism.tex").write_text("\n".join(lines) + "\n")

max_identity = gaps["identity_error"].abs().max()
summary_lines = [
    "# PWT sample-composition mechanism",
    "",
    "The expanding-window sample is divided into a 60-country fixed core",
    "observed at all four endpoints and countries available only in the later",
    "window. For each outcome, the pooled OLS numerator is decomposed exactly",
    "into within-core, within-entrant, and between-group cross-products.",
    "",
    f"Maximum pooled-slope identity error: {max_identity:.2e}.",
    "",
    "## Residual-growth results",
    "",
    "| Dataset | Window | Entrants | Full beta | Core beta (rebenchmarked) | Entrant beta (full benchmark) | Between term |",
    "|---|---:|---:|---:|---:|---:|---:|",
]
for row in residual.itertuples():
    summary_lines.append(
        f"| {row.dataset} | {row.start_year}-{row.end_year} | "
        f"{row.entrant_countries} | {row.full_beta:.4f} | "
        f"{row.core_beta_rebenchmarked:.4f} | "
        f"{row.entrant_beta_full_benchmark:.4f} | "
        f"{row.between_group_beta_contribution:.4f} |"
    )

summary_lines += [
    "",
    "`exact_slope_components.csv` contains the complete additive accounting;",
    "group-specific betas used in that identity retain the full-sample common",
    "increment, while the core comparison recomputes its own benchmark to",
    "match the fixed-sample robustness design;",
    "`group_moments.csv` reports initial-level and increment differences; and",
    "`entrant_leave_one_out.csv` identifies influential coverage entrants.",
]
(OUT / "RESULTS.md").write_text("\n".join(summary_lines) + "\n")

print(residual.to_string(index=False))
print(f"Maximum identity error: {max_identity:.3e}")
