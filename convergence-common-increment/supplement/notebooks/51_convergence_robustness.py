#!/usr/bin/env python
"""Build composition, increment, and conditional-convergence robustness checks."""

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
    denominator_decomposition,
)
from src.data_loader import load_bcl_data, load_penn_world_tables  # noqa: E402

OUT = ROOT / "output" / "convergence_denominator_robustness"
TABLES = ROOT / "papers" / "convergence_denominator" / "tables"
OUT.mkdir(parents=True, exist_ok=True)
TABLES.mkdir(parents=True, exist_ok=True)

WINDOWS = {
    "BCL PPP TFP": [(1960, 1980), (1980, 2000), (2000, 2020)],
    "PWT production TFP": [(1959, 1979), (1979, 1999), (1999, 2019)],
    "PWT welfare TFP": [(1959, 1979), (1979, 1999), (1999, 2019)],
}


def label(value: str) -> str:
    return (
        value.replace("PWT production TFP", "PWT production")
        .replace("PWT welfare TFP", "PWT welfare")
        .replace("BCL PPP TFP", "BCL PPP")
    )


def pwt_panel(pwt: pd.DataFrame, start: int, dataset: str) -> pd.DataFrame:
    welfare = dataset == "PWT welfare TFP"
    return bridge_pwt_levels(
        pwt,
        start,
        time_series_column="tfp_welfare" if welfare else "tfp",
        cross_section_column="tfp_welfare_cross" if welfare else "tfp_cross",
        output_column="level",
    )


def add_diagnostics(row: dict[str, float | int | str]) -> dict[str, float | int | str]:
    beta = float(row["actual_beta"])
    residual = float(row["residual_beta"])
    row["residual_beta_attenuation"] = (
        1 - abs(residual) / abs(beta) if abs(beta) > 1e-8 else np.nan
    )
    row["beta_identity_error"] = beta - float(row["denominator_beta"]) - residual
    return row


bcl = load_bcl_data()
pwt = load_penn_world_tables()
pwt["log_human_capital"] = np.where(
    pwt["human_capital"].gt(0), np.log(pwt["human_capital"]), np.nan
)
pwt["log_capital_output_ratio"] = np.where(
    pwt["capital_cross"].gt(0) & pwt["output_cross"].gt(0),
    np.log(pwt["capital_cross"] / pwt["output_cross"]),
    np.nan,
)

# 1. Hold country composition fixed across all three endpoint windows.
fixed_samples = {
    "BCL PPP TFP": common_country_sample(
        bcl, [1960, 1980, 2000, 2020], columns=["tfp"]
    )
}
for dataset, ts, cs in [
    ("PWT production TFP", "tfp", "tfp_cross"),
    ("PWT welfare TFP", "tfp_welfare", "tfp_welfare_cross"),
]:
    fixed_samples[dataset] = common_country_sample(
        pwt, [1959, 1979, 1999, 2019], columns=[ts, cs]
    )

fixed_rows = []
for dataset, windows in WINDOWS.items():
    for start, end in windows:
        panel = bcl if dataset == "BCL PPP TFP" else pwt_panel(pwt, start, dataset)
        level = "tfp" if dataset == "BCL PPP TFP" else "level"
        for sample, countries in [("window-specific", None), ("fixed", fixed_samples[dataset])]:
            use = panel if countries is None else panel[panel["country"].isin(countries)]
            _, stats = denominator_decomposition(use, start, end, level_column=level)
            stats.update({"dataset": dataset, "sample": sample})
            fixed_rows.append(add_diagnostics(stats))

fixed = pd.DataFrame(fixed_rows)
fixed.to_csv(OUT / "fixed_sample_comparison.csv", index=False)

# 2. Replace the mean common increment with outlier-resistant alternatives.
increment_rows = []
for dataset, windows in WINDOWS.items():
    for start, end in windows:
        panel = bcl if dataset == "BCL PPP TFP" else pwt_panel(pwt, start, dataset)
        level = "tfp" if dataset == "BCL PPP TFP" else "level"
        for method in ["mean", "median", "trimmed_mean"]:
            _, stats = denominator_decomposition(
                panel,
                start,
                end,
                level_column=level,
                increment_method=method,
                trim_fraction=0.1,
            )
            stats.update({"dataset": dataset, "method": method})
            increment_rows.append(add_diagnostics(stats))

increments = pd.DataFrame(increment_rows)
increments.to_csv(OUT / "increment_method_comparison.csv", index=False)

# 3. Conditional beta: predetermined human capital and capital-output ratio.
# These are start-year controls and are applied to all three components using
# exactly the same observations, preserving the coefficient identity.
conditional_rows = []
controls = ["log_human_capital", "log_capital_output_ratio"]
for dataset in ["PWT production TFP", "PWT welfare TFP"]:
    for start, end in WINDOWS[dataset]:
        panel = pwt_panel(pwt, start, dataset)
        for specification, covariates in [("unconditional", []), ("conditional", controls)]:
            _, stats = denominator_decomposition(
                panel,
                start,
                end,
                level_column="level",
                control_columns=covariates,
            )
            stats.update({"dataset": dataset, "specification": specification})
            conditional_rows.append(add_diagnostics(stats))

conditional = pd.DataFrame(conditional_rows)
conditional.to_csv(OUT / "conditional_comparison.csv", index=False)

# 4. Influence audit: recompute primary mean-increment results omitting one country.
influence_rows = []
for dataset, windows in WINDOWS.items():
    for start, end in windows:
        panel = bcl if dataset == "BCL PPP TFP" else pwt_panel(pwt, start, dataset)
        level = "tfp" if dataset == "BCL PPP TFP" else "level"
        countries, _ = denominator_decomposition(panel, start, end, level_column=level)
        for omitted in countries["country"]:
            _, stats = denominator_decomposition(
                panel[panel["country"].ne(omitted)], start, end, level_column=level
            )
            stats.update({"dataset": dataset, "omitted_country": omitted})
            influence_rows.append(add_diagnostics(stats))

influence = pd.DataFrame(influence_rows)
influence.to_csv(OUT / "leave_one_country_out.csv", index=False)

influence_summary = (
    influence.groupby(["dataset", "start_year", "end_year"], as_index=False)
    .agg(
        omissions=("omitted_country", "size"),
        denominator_beta_min=("denominator_beta", "min"),
        denominator_beta_max=("denominator_beta", "max"),
        residual_beta_min=("residual_beta", "min"),
        residual_beta_max=("residual_beta", "max"),
        denominator_sign_stability=("denominator_beta", lambda x: max((x < 0).mean(), (x > 0).mean())),
    )
)
influence_summary.to_csv(OUT / "leave_one_country_out_summary.csv", index=False)

# Manuscript tables.
fixed_table = fixed[fixed["sample"].eq("fixed")]
lines = [
    r"\begin{tabular}{llrrrr}",
    r"\toprule",
    r"Dataset & Period & $N$ & Conventional $\beta$ & Denominator $\beta^D$ & Residual $\beta^R$ \\",
    r"\midrule",
]
for row in fixed_table.itertuples():
    lines.append(
        f"{label(row.dataset)} & {row.start_year}--{row.end_year} & {row.countries:d} & "
        f"{row.actual_beta:.4f} & {row.denominator_beta:.4f} & {row.residual_beta:.4f} \\\\"
    )
lines.extend([r"\bottomrule", r"\end{tabular}"])
(TABLES / "fixed_sample_robustness.tex").write_text("\n".join(lines) + "\n")

lines = [
    r"\begin{tabular}{llrrr}",
    r"\toprule",
    r"Dataset & Period & Mean & Median & 10\% trimmed mean \\",
    r"\midrule",
]
for (dataset, start, end), group in increments.groupby(
    ["dataset", "start_year", "end_year"], sort=False
):
    values = group.set_index("method")["denominator_beta"]
    lines.append(
        f"{label(dataset)} & {start}--{end} & {values['mean']:.4f} & "
        f"{values['median']:.4f} & {values['trimmed_mean']:.4f} \\\\"
    )
lines.extend([r"\bottomrule", r"\end{tabular}"])
(TABLES / "increment_robustness.tex").write_text("\n".join(lines) + "\n")

conditional_table = conditional[conditional["specification"].eq("conditional")]
lines = [
    r"\begin{tabular}{llrrrr}",
    r"\toprule",
    r"Dataset & Period & $N$ & Conventional $\beta$ & Denominator $\beta^D$ & Residual $\beta^R$ \\",
    r"\midrule",
]
for row in conditional_table.itertuples():
    lines.append(
        f"{label(row.dataset)} & {row.start_year}--{row.end_year} & {row.countries:d} & "
        f"{row.actual_beta:.4f} & {row.denominator_beta:.4f} & {row.residual_beta:.4f} \\\\"
    )
lines.extend([r"\bottomrule", r"\end{tabular}"])
(TABLES / "conditional_robustness.tex").write_text("\n".join(lines) + "\n")

max_identity_error = max(
    fixed["beta_identity_error"].abs().max(),
    increments["beta_identity_error"].abs().max(),
    conditional["beta_identity_error"].abs().max(),
)
fixed_counts = {dataset: len(countries) for dataset, countries in fixed_samples.items()}
(OUT / "RESULTS.md").write_text(
    "# Convergence-paper robustness results\n\n"
    "The audit separates four threats rather than combining them into one robustness label.\n\n"
    f"- Fixed samples contain {fixed_counts['BCL PPP TFP']} BCL, "
    f"{fixed_counts['PWT production TFP']} PWT production, and "
    f"{fixed_counts['PWT welfare TFP']} PWT welfare countries observed at all four endpoints.\n"
    "- Increment robustness compares the mean benchmark with the median and a symmetric 10% trimmed mean.\n"
    "- Conditional PWT estimates use start-year log human capital and log capital-output ratio; "
    "the same controls and observations enter all three component regressions.\n"
    "- Leave-one-country-out files expose influential observations rather than hiding them in a single range.\n"
    f"- The largest numerical beta-identity error is {max_identity_error:.2e}.\n\n"
    "See the CSV files for all coefficients, HC1 standard errors, sample counts, and diagnostics.\n"
)

print(f"Wrote robustness package to {OUT}")
