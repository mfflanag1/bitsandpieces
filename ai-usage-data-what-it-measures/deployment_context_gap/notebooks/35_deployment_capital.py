#!/usr/bin/env python
"""Deployment capital paper: prospective empirical gates.

The locked protocol is papers/deployment_capital/RESEARCH_PROTOCOL.md.
This script evaluates the registered AEI and HATCH specifications and writes
paper-ready tables, figures, and a machine-readable gate verdict.
"""

from __future__ import annotations

import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd

from src.deployment_capital import (
    bootstrap_gap,
    build_legacy_context_gap,
    build_monthly_context_gap,
    classify_verifiability,
    estimate_registered_hatch_interactions,
    estimate_registered_legacy_gaps,
    load_hatch_growth,
    overlap_sample,
    platform_covariate_balance,
)


OUT = ROOT / "outputs"
OUT.mkdir(parents=True, exist_ok=True)
W6 = ROOT / "inputs/task_parity_dataset.csv"
LEGACY_CONSUMER = (
    ROOT / "data/ai_exposure/anthropic_economic_index/"
    "aei_raw_claude_ai.csv"
)
LEGACY_API = ROOT / "data/ai_exposure/aei_vintages/aei_api_2025_11.csv"
MONTHLY_DIR = (
    ROOT / "data/ai_exposure/aei_vintages/release_2026_06_26"
)
MONTHLY_CONSUMER = MONTHLY_DIR / "aei_claude_ai_2026-06-26.csv"
MONTHLY_API = MONTHLY_DIR / "aei_1p_api_2026-06-26.csv"
HATCH = (
    ROOT / "data/technology_diffusion/hatch_2_0/HATCH_2_0.zip"
)

plt.rcParams.update(
    {
        "font.family": "serif",
        "font.size": 11,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "figure.dpi": 160,
        "savefig.dpi": 300,
        "savefig.bbox": "tight",
    }
)


print("AEI legacy same-task comparison")
legacy = build_legacy_context_gap(LEGACY_CONSUMER, LEGACY_API, W6)
legacy["human_only_time"] = legacy[
    ["human_only_time_consumer", "human_only_time_api"]
].mean(axis=1)
legacy["task_success"] = legacy[
    ["task_success_consumer", "task_success_api"]
].mean(axis=1)
legacy["human_education_years"] = legacy[
    ["human_education_years_consumer", "human_education_years_api"]
].mean(axis=1)
legacy["log_task_hourly_wage"] = np.log(legacy["task_hourly_wage"])
legacy["verifiability"] = legacy["task_consumer"].map(
    classify_verifiability
)
legacy.to_csv(OUT / "table_aei_legacy_task_gaps.csv", index=False)

legacy_estimates = estimate_registered_legacy_gaps(legacy)
legacy_estimates["release"] = "2025-11 legacy"

balance = platform_covariate_balance(
    legacy,
    [
        "human_only_time",
        "task_success",
        "human_education_years",
        "log_task_hourly_wage",
    ],
)
balance.to_csv(OUT / "table_aei_covariate_balance.csv", index=False)

primary_overlap = overlap_sample(legacy, 0.05, 0.95)
heterogeneity_rows = []
for group, frame in primary_overlap.groupby("verifiability"):
    result = bootstrap_gap(frame, "wage_bill_weight")
    heterogeneity_rows.append(
        {"verifiability": group, **result.__dict__}
    )
heterogeneity = pd.DataFrame(heterogeneity_rows)
heterogeneity.to_csv(
    OUT / "table_aei_verifiability_heterogeneity.csv", index=False
)


print("AEI June-2026-schema replications")
monthly = build_monthly_context_gap(
    MONTHLY_CONSUMER, MONTHLY_API, W6
)
monthly["verifiability"] = monthly["task_consumer"].map(
    classify_verifiability
)
monthly.to_csv(OUT / "table_aei_monthly_task_gaps.csv", index=False)
monthly_estimate_frames = []
for date_start, frame in monthly.groupby("date_start"):
    estimates = estimate_registered_legacy_gaps(frame)
    estimates["release"] = f"{date_start[:7]} monthly"
    monthly_estimate_frames.append(estimates)
monthly_estimates = pd.concat(monthly_estimate_frames, ignore_index=True)
aei_estimates = pd.concat(
    [legacy_estimates, monthly_estimates], ignore_index=True
)
aei_estimates.to_csv(OUT / "table_aei_registered_estimates.csv", index=False)


print("HATCH capacity-complementarity tests")
hatch = load_hatch_growth(HATCH)
hatch_primary, hatch_robustness = estimate_registered_hatch_interactions(
    hatch
)
hatch_primary.to_csv(OUT / "table_hatch_primary.csv", index=False)
hatch_robustness.to_csv(OUT / "table_hatch_robustness.csv", index=False)


primary_aei = aei_estimates[
    aei_estimates["estimand"].eq("wage_bill_weight")
]
aei_pass = bool(
    (primary_aei["estimate"] >= 0.15).all()
    and (primary_aei["ci_low"] > 0).all()
)
hatch_pass_rows = []
for row in hatch_primary.itertuples():
    exclusions = hatch_robustness[
        hatch_robustness["friction"].eq(row.friction)
        & hatch_robustness["specification"].eq("leave one family out")
    ]
    hatch_pass_rows.append(
        bool(
            row.coefficient > 0
            and row.holm_p_value < 0.05
            and (exclusions["coefficient"] > 0).all()
        )
    )
hatch_pass = any(hatch_pass_rows)
verdict = {
    "protocol": "papers/deployment_capital/RESEARCH_PROTOCOL.md",
    "aei_gate_passes": aei_pass,
    "hatch_gate_passes": hatch_pass,
    "paper_branch": (
        "joint observational complementarity paper"
        if aei_pass and hatch_pass
        else "AEI deployment-context measurement paper with HATCH null"
        if aei_pass
        else "historical diffusion paper with AEI descriptive motivation"
        if hatch_pass
        else "stop as research memo"
    ),
    "causal_claim_authorized": False,
}
(OUT / "gate_verdict.json").write_text(
    json.dumps(verdict, indent=2) + "\n"
)


def interval_cell(row: pd.Series) -> str:
    return (
        f"{row['estimate'] * 100:.1f} "
        f"[{row['ci_low'] * 100:.1f}, {row['ci_high'] * 100:.1f}]"
    )


def write_context_table() -> None:
    data = aei_estimates[aei_estimates["trim_lower"].eq(0.05)].copy()
    release_labels = {
        "2025-11 legacy": "November 2025",
        "2026-04 monthly": "April 2026",
        "2026-05 monthly": "May 2026",
    }
    lines = [
        r"\begin{tabular}{lccccr}",
        r"\toprule",
        r"Release & Wage-bill & Equal-task & Overlap & $N_{\mathrm{WB}}$ & WB coverage \\",
        r"\midrule",
    ]
    for release in release_labels:
        subset = data[data["release"].eq(release)].set_index("estimand")
        wage = subset.loc["wage_bill_weight"]
        lines.append(
            f"{release_labels[release]} & {interval_cell(wage)} & "
            f"{interval_cell(subset.loc['equal_task_weight'])} & "
            f"{interval_cell(subset.loc['harmonic_overlap_weight'])} & "
            f"{int(wage['n_tasks']):,} & "
            f"{wage['external_wage_bill_coverage'] * 100:.1f}\\% "
            + r"\\"
        )
    lines.extend([r"\bottomrule", r"\end{tabular}"])
    (OUT / "table_context_main.tex").write_text("\n".join(lines) + "\n")


def write_sensitivity_table() -> None:
    data = primary_aei.copy()
    release_labels = {
        "2025-11 legacy": "November 2025",
        "2026-04 monthly": "April 2026",
        "2026-05 monthly": "May 2026",
    }
    lines = [
        r"\begin{tabular}{lcccr}",
        r"\toprule",
        r"Release & Tilt trim & Gap & $N$ & WB coverage \\",
        r"\midrule",
    ]
    for release in release_labels:
        for row in data[data["release"].eq(release)].itertuples():
            trim = f"[{row.trim_lower:.2f}, {row.trim_upper:.2f}]"
            gap = (
                f"{row.estimate * 100:.1f} "
                f"[{row.ci_low * 100:.1f}, {row.ci_high * 100:.1f}]"
            )
            lines.append(
                f"{release_labels[release]} & {trim} & {gap} & "
                f"{row.n_tasks:,} & "
                f"{row.external_wage_bill_coverage * 100:.1f}\\% "
                + r"\\"
            )
    lines.extend([r"\bottomrule", r"\end{tabular}"])
    (OUT / "table_context_sensitivity.tex").write_text(
        "\n".join(lines) + "\n"
    )


def write_hatch_table() -> None:
    labels = {
        "customization": "Customization",
        "complexity": "Complexity",
        "log_coarseness": "Log first-commercial price",
    }
    lines = [
        r"\begin{tabular}{lcccrr}",
        r"\toprule",
        r"Friction & Interaction & SE & Holm $p$ & Observations & Technologies \\",
        r"\midrule",
    ]
    for row in hatch_primary.itertuples():
        lines.append(
            f"{labels[row.friction]} & {row.coefficient:.4f} & "
            f"{row.standard_error:.4f} & {row.holm_p_value:.3f} & "
            f"{row.n_obs:,} & {row.n_technologies:,} "
            + r"\\"
        )
    lines.extend([r"\bottomrule", r"\end{tabular}"])
    (OUT / "table_hatch_main.tex").write_text("\n".join(lines) + "\n")


def write_heterogeneity_table() -> None:
    lines = [
        r"\begin{tabular}{lccr}",
        r"\toprule",
        r"Task class & Wage-bill gap & 95\% CI & Tasks \\",
        r"\midrule",
    ]
    for row in heterogeneity.sort_values("verifiability").itertuples():
        lines.append(
            f"{row.verifiability.capitalize()} & "
            f"{row.estimate * 100:.1f} & "
            f"[{row.ci_low * 100:.1f}, {row.ci_high * 100:.1f}] & "
            f"{row.n_tasks:,} "
            + r"\\"
        )
    lines.extend([r"\bottomrule", r"\end{tabular}"])
    (OUT / "table_verifiability.tex").write_text("\n".join(lines) + "\n")


write_context_table()
write_sensitivity_table()
write_hatch_table()
write_heterogeneity_table()


print("Figures")
fig, ax = plt.subplots(figsize=(9.2, 5.5))
plot_data = aei_estimates[
    aei_estimates["trim_lower"].eq(0.05)
    & aei_estimates["estimand"].isin(
        ["wage_bill_weight", "equal_task_weight", "harmonic_overlap_weight"]
    )
].copy()
release_order = [
    "2025-11 legacy", "2026-04 monthly", "2026-05 monthly",
]
estimand_order = [
    "wage_bill_weight", "equal_task_weight", "harmonic_overlap_weight",
]
labels = {
    "wage_bill_weight": "External wage-bill",
    "equal_task_weight": "Equal task",
    "harmonic_overlap_weight": "Harmonic overlap",
}
colors = {
    "wage_bill_weight": "#1b4965",
    "equal_task_weight": "#5fa8d3",
    "harmonic_overlap_weight": "#ca6702",
}
offsets = [-0.18, 0, 0.18]
for offset, estimand in zip(offsets, estimand_order):
    subset = (
        plot_data[plot_data["estimand"].eq(estimand)]
        .set_index("release")
        .reindex(release_order)
    )
    x = np.arange(len(release_order)) + offset
    ax.errorbar(
        x,
        subset["estimate"] * 100,
        yerr=np.vstack(
            [
                (subset["estimate"] - subset["ci_low"]) * 100,
                (subset["ci_high"] - subset["estimate"]) * 100,
            ]
        ),
        fmt="o",
        capsize=3,
        color=colors[estimand],
        label=labels[estimand],
    )
ax.axhline(0, color="black", linewidth=0.8)
ax.axhline(15, color="#777777", linestyle="--", linewidth=0.9)
ax.text(2.42, 15.8, "registered 15pp gate", ha="right", color="#666666")
ax.set_xticks(range(len(release_order)))
ax.set_xticklabels(["Nov. 2025", "Apr. 2026", "May 2026"])
ax.set_ylabel("API - consumer automation share (percentage points)")
ax.set_title("Same-task deployment-context gaps remain large under external weights")
ax.legend(frameon=False, ncol=3, loc="lower left")
fig.savefig(OUT / "fig_context_gap.png")
fig.savefig(OUT / "fig_context_gap.pdf")
plt.close(fig)

fig, ax = plt.subplots(figsize=(8.2, 4.8))
hatch_plot = hatch_primary.copy()
pretty = {
    "customization": "Customization",
    "complexity": "Complexity",
    "log_coarseness": "Log first-commercial price",
}
y = np.arange(len(hatch_plot))
ax.errorbar(
    hatch_plot["coefficient"],
    y,
    xerr=np.vstack(
        [
            hatch_plot["coefficient"] - hatch_plot["ci_low"],
            hatch_plot["ci_high"] - hatch_plot["coefficient"],
        ]
    ),
    fmt="o",
    color="#1b4965",
    capsize=3,
)
ax.axvline(0, color="black", linewidth=0.8)
ax.set_yticks(y)
ax.set_yticklabels([pretty[value] for value in hatch_plot["friction"]])
ax.set_xlabel("Capacity x deployment-friction coefficient")
ax.set_title("No historical capacity-complementarity interaction is detected")
fig.savefig(OUT / "fig_hatch_interactions.png")
fig.savefig(OUT / "fig_hatch_interactions.pdf")
plt.close(fig)

fig, ax = plt.subplots(figsize=(8.5, 5.2))
classes = ["verifiable", "middle", "unverifiable"]
colors_by_class = {
    "verifiable": "#2a9d8f",
    "middle": "#6c757d",
    "unverifiable": "#e76f51",
}
for group in classes:
    values = primary_overlap.loc[
        primary_overlap["verifiability"].eq(group), "automation_gap"
    ].dropna().sort_values().to_numpy()
    if len(values):
        cumulative = np.arange(1, len(values) + 1) / len(values)
        ax.plot(
            values * 100,
            cumulative,
            label=group.capitalize(),
            color=colors_by_class[group],
        )
ax.axvline(0, color="black", linewidth=0.8)
ax.set_xlabel("Task-level API - consumer automation gap (percentage points)")
ax.set_ylabel("Cumulative share of tasks")
ax.set_title("The deployment-context gap spans all verifiability classes")
ax.legend(frameon=False)
fig.savefig(OUT / "fig_gap_distribution.png")
fig.savefig(OUT / "fig_gap_distribution.pdf")
plt.close(fig)

print(json.dumps(verdict, indent=2))
print(aei_estimates[
    aei_estimates["estimand"].eq("wage_bill_weight")
][
    [
        "release", "trim_lower", "estimate", "ci_low", "ci_high",
        "n_tasks", "external_wage_bill_coverage",
    ]
].to_string(index=False))
print(hatch_primary[
    [
        "friction", "coefficient", "standard_error", "p_value",
        "holm_p_value", "n_obs", "n_technologies",
    ]
].to_string(index=False))
