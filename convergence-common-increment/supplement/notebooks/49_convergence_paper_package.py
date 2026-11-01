#!/usr/bin/env python
"""Build paper-ready convergence-denominator tables, inference, and figures."""

from __future__ import annotations

from pathlib import Path
import sys

import matplotlib.pyplot as plt
import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from src.convergence_denominator import (
    bootstrap_decomposition,
    bridge_pwt_levels,
    denominator_decomposition,
    summarize_bootstrap,
    window_atlas,
)
from src.data_loader import load_bcl_data, load_penn_world_tables

OUT = ROOT / "output" / "convergence_denominator_paper"
OUT.mkdir(parents=True, exist_ok=True)


def pwt_atlas(
    pwt: pd.DataFrame,
    starts: list[int],
    horizon: int,
    *,
    welfare: bool,
) -> pd.DataFrame:
    rows = []
    ts = "tfp_welfare" if welfare else "tfp"
    cs = "tfp_welfare_cross" if welfare else "tfp_cross"
    label = "PWT welfare TFP" if welfare else "PWT production TFP"
    for start in starts:
        if start + horizon > int(pwt.year.max()):
            continue
        bridged = bridge_pwt_levels(
            pwt,
            start,
            time_series_column=ts,
            cross_section_column=cs,
            output_column="level",
        )
        try:
            _, stats = denominator_decomposition(
                bridged, start, start + horizon, level_column="level"
            )
        except ValueError:
            continue
        if stats["countries"] >= 25:
            stats["dataset"] = label
            stats["horizon"] = horizon
            rows.append(stats)
    return pd.DataFrame(rows)


bcl = load_bcl_data()
pwt = load_penn_world_tables()

# Rolling windows are descriptive stability checks, not independent observations.
atlas_parts = []
for horizon in [10, 15, 20, 25, 30]:
    bcl_part = window_atlas(
        bcl,
        list(range(1950, 2021 - horizon, 5)),
        horizon=horizon,
        minimum_countries=20,
    )
    bcl_part["dataset"] = "BCL PPP TFP"
    bcl_part["horizon"] = horizon
    atlas_parts.extend([
        bcl_part,
        pwt_atlas(pwt, list(range(1960, 2020 - horizon, 5)), horizon, welfare=False),
        pwt_atlas(pwt, list(range(1960, 2020 - horizon, 5)), horizon, welfare=True),
    ])
robustness = pd.concat(atlas_parts, ignore_index=True, sort=False)
robustness["residual_beta_attenuation"] = np.where(
    robustness.actual_beta.abs() > 1e-8,
    1 - robustness.residual_beta.abs() / robustness.actual_beta.abs(),
    np.nan,
)
robustness.to_csv(OUT / "rolling_horizon_atlas.csv", index=False)

horizon_summary = (
    robustness[robustness.actual_beta.lt(0)]
    .groupby(["dataset", "horizon"], as_index=False)
    .agg(
        windows=("actual_beta", "size"),
        median_actual_beta=("actual_beta", "median"),
        median_denominator_beta=("denominator_beta", "median"),
        median_residual_beta=("residual_beta", "median"),
        median_denominator_share=("denominator_share_of_negative_beta", "median"),
        median_attenuation=("residual_beta_attenuation", "median"),
        median_quintile_switch=("growth_quintile_switch_share", "median"),
    )
)
horizon_summary.to_csv(OUT / "horizon_summary.csv", index=False)

# Non-overlapping benchmark periods within each data family.
specifications = [
    ("BCL PPP TFP", 1960, 1980, bcl, "tfp"),
    ("BCL PPP TFP", 1980, 2000, bcl, "tfp"),
    ("BCL PPP TFP", 2000, 2020, bcl, "tfp"),
]
for welfare, label in [(False, "PWT production TFP"), (True, "PWT welfare TFP")]:
    ts = "tfp_welfare" if welfare else "tfp"
    cs = "tfp_welfare_cross" if welfare else "tfp_cross"
    for start, end in [(1959, 1979), (1979, 1999), (1999, 2019)]:
        bridge = bridge_pwt_levels(
            pwt,
            start,
            time_series_column=ts,
            cross_section_column=cs,
            output_column="level",
        )
        specifications.append((label, start, end, bridge, "level"))

primary_rows = []
bootstrap_rows = []
for index, (dataset, start, end, panel, level_column) in enumerate(specifications):
    countries, stats = denominator_decomposition(
        panel, start, end, level_column=level_column
    )
    stats["dataset"] = dataset
    stats["residual_beta_attenuation"] = (
        1 - abs(stats["residual_beta"]) / abs(stats["actual_beta"])
        if abs(stats["actual_beta"]) > 1e-8
        else np.nan
    )
    primary_rows.append(stats)
    countries.insert(0, "dataset", dataset)
    countries.insert(1, "start_year", start)
    countries.insert(2, "end_year", end)
    countries.to_csv(
        OUT / f"countries_{dataset.lower().replace(' ', '_')}_{start}_{end}.csv",
        index=False,
    )
    bootstrap_path = OUT / f"bootstrap_{dataset.lower().replace(' ', '_')}_{start}_{end}.csv"
    if bootstrap_path.exists():
        draws = pd.read_csv(bootstrap_path)
    else:
        draws = bootstrap_decomposition(
            panel,
            start,
            end,
            level_column=level_column,
            draws=1999,
            seed=260807 + index,
        )
        draws.insert(0, "dataset", dataset)
        draws.to_csv(bootstrap_path, index=False)
    boot = summarize_bootstrap(draws)
    boot.update({"dataset": dataset, "start_year": start, "end_year": end})
    bootstrap_rows.append(boot)

primary = pd.DataFrame(primary_rows)
bootstrap_summary = pd.DataFrame(bootstrap_rows)
primary.to_csv(OUT / "primary_nonoverlapping_windows.csv", index=False)
bootstrap_summary.to_csv(OUT / "bootstrap_summary.csv", index=False)

# LaTeX tables are generated from the same frames used for the CSV archive.
table_dir = ROOT / "papers" / "convergence_denominator" / "tables"
table_dir.mkdir(parents=True, exist_ok=True)


def tex_label(value: str) -> str:
    return value.replace("PWT production TFP", "PWT production").replace(
        "PWT welfare TFP", "PWT welfare"
    ).replace("BCL PPP TFP", "BCL PPP")


primary_lines = [
    r"\begin{tabular}{llrrrr}",
    r"\toprule",
    r"Dataset & Period & $N$ & Conventional $\beta$ & Denominator $\beta^D$ & Residual $\beta^R$ \\",
    r"\midrule",
]
for row in primary.itertuples():
    period = f"{row.start_year}--{row.end_year}"
    primary_lines.append(
        f"{tex_label(row.dataset)} & {period} & {row.countries:d} & "
        f"{row.actual_beta:.4f} & {row.denominator_beta:.4f} & {row.residual_beta:.4f} \\\\"
    )
primary_lines.extend([r"\bottomrule", r"\end{tabular}"])
(table_dir / "primary_decomposition.tex").write_text("\n".join(primary_lines) + "\n")

bootstrap_lines = [
    r"\begin{tabular}{llrrr}",
    r"\toprule",
    r"Dataset & Period & $\Pr(\beta^D/\beta\geq 0.5)$ & $\Pr(\beta^R\geq 0)$ & Median share \\",
    r"\midrule",
]
for row in bootstrap_summary.itertuples():
    period = f"{row.start_year}--{row.end_year}"
    bootstrap_lines.append(
        f"{tex_label(row.dataset)} & {period} & "
        f"{row.prob_denominator_share_ge_half:.2f} & "
        f"{row.prob_residual_beta_nonnegative:.2f} & "
        f"{row.denominator_share_of_negative_beta_p50:.2f} \\\\"
    )
bootstrap_lines.extend([r"\bottomrule", r"\end{tabular}"])
(table_dir / "bootstrap_inference.tex").write_text("\n".join(bootstrap_lines) + "\n")

horizon_lines = [
    r"\begin{tabular}{lrrrrr}",
    r"\toprule",
    r"Dataset & 10 years & 15 years & 20 years & 25 years & 30 years \\",
    r"\midrule",
]
for dataset, group in horizon_summary.groupby("dataset", sort=False):
    values = group.set_index("horizon")["median_denominator_share"]
    horizon_lines.append(
        tex_label(dataset)
        + " & "
        + " & ".join(f"{values.get(h, np.nan):.2f}" for h in [10, 15, 20, 25, 30])
        + r" \\"
    )
horizon_lines.extend([r"\bottomrule", r"\end{tabular}"])
(table_dir / "horizon_robustness.tex").write_text("\n".join(horizon_lines) + "\n")

# Figure 1: decomposition of conventional beta in non-overlapping periods.
plot = primary.copy()
plot["period"] = plot.start_year.astype(str) + "–" + plot.end_year.astype(str)
plot["label"] = plot.dataset.str.replace(" TFP", "", regex=False) + "\n" + plot.period
x = np.arange(len(plot))
fig, ax = plt.subplots(figsize=(11, 5.8))
ax.bar(x, plot.denominator_beta, label="Mechanical denominator component", color="#4472C4")
ax.bar(x, plot.residual_beta, bottom=plot.denominator_beta, label="Residual component", color="#ED7D31")
ax.axhline(0, color="black", linewidth=0.8)
ax.scatter(x, plot.actual_beta, color="black", marker="D", s=28, label="Conventional beta", zorder=4)
ax.set_ylabel("Annual growth slope on log initial TFP")
ax.set_xticks(x, plot.label, rotation=35, ha="right")
ax.set_title("Conventional convergence combines denominator arithmetic and a residual component")
ax.legend(frameon=False, ncol=2)
fig.tight_layout()
fig.savefig(OUT / "figure_beta_decomposition.png", dpi=200)
plt.close(fig)

# Figure 2: rolling 20-year share, explicitly shown as dependent windows.
twenty = robustness[(robustness.horizon.eq(20)) & robustness.actual_beta.lt(0)].copy()
fig, ax = plt.subplots(figsize=(9.5, 5.5))
for dataset, group in twenty.groupby("dataset"):
    ax.plot(group.start_year, group.denominator_share_of_negative_beta, marker="o", label=dataset)
ax.axhline(0.5, color="#666666", linestyle="--", linewidth=1, label="50% benchmark")
ax.axhline(1.0, color="black", linestyle=":", linewidth=1)
ax.set_xlabel("Window start year (20-year rolling windows)")
ax.set_ylabel("Mechanical denominator beta / conventional beta")
ax.set_title("The denominator contribution is large but regime- and measure-dependent")
ax.legend(frameon=False)
fig.tight_layout()
fig.savefig(OUT / "figure_rolling_share.png", dpi=200)
plt.close(fig)

# Honest updated summary after the expanded robustness audit.
bcl20 = horizon_summary[(horizon_summary.dataset.eq("BCL PPP TFP")) & horizon_summary.horizon.eq(20)].iloc[0]
pwt20 = horizon_summary[(horizon_summary.dataset.eq("PWT production TFP")) & horizon_summary.horizon.eq(20)].iloc[0]
welfare20 = horizon_summary[(horizon_summary.dataset.eq("PWT welfare TFP")) & horizon_summary.horizon.eq(20)].iloc[0]
(OUT / "RESULTS.md").write_text(f"""# Convergence Denominator: paper-package results

## Updated interpretation

The expanded audit confirms a real denominator mechanism but rejects a universal 94% headline. The earlier pooled median combined overlapping windows and different data families. Rolling windows remain useful descriptive stability checks, but they are not independent observations.

For 20-year negative-beta windows, the median denominator shares are:

- BCL PPP TFP: **{bcl20.median_denominator_share:.1%}** across {int(bcl20.windows)} rolling windows.
- PWT production TFP: **{pwt20.median_denominator_share:.1%}** across {int(pwt20.windows)} rolling windows.
- PWT welfare TFP: **{welfare20.median_denominator_share:.1%}** across {int(welfare20.windows)} rolling windows.

The sign and magnitude vary by period. When the common absolute increment is negative, denominator arithmetic can oppose conventional convergence rather than create it. This regime variation is economically informative and makes the paper stronger: beta convergence is a composite statistic whose interpretation changes with the level law and the sign of common innovation.

## Inference

`bootstrap_summary.csv` reports 1,999 country-resampling draws for each non-overlapping benchmark period. Formal uncertainty is within-period; no claim treats the rolling windows as independent replications.

## Paper claim

The defensible contribution is a decomposition and diagnostic, not a claim that convergence is “mostly mechanical” everywhere. Every convergence regression should report conventional beta, the common-increment denominator component, and the residual coefficient separately.
""")
print(primary[["dataset", "start_year", "end_year", "countries", "actual_beta", "denominator_beta", "residual_beta", "denominator_share_of_negative_beta"]].to_string(index=False))
