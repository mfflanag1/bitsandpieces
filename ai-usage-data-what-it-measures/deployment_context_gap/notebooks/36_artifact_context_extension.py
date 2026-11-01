#!/usr/bin/env python
"""Prospective artifact-composition extension to the deployment-context paper."""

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

from src.artifact_context import (
    build_artifact_context_gap,
    clustered_task_bootstrap_mean,
    clustered_task_bootstrap_quantile,
    fit_artifact_adjusted_gap,
)
from src.deployment_capital import overlap_sample


DATA = ROOT / "data/ai_exposure/aei_vintages/release_2026_06_26"
CONSUMER = DATA / "aei_claude_ai_2026-06-26.csv"
API = DATA / "aei_1p_api_2026-06-26.csv"
W6 = ROOT / "inputs/task_parity_dataset.csv"
OUT = ROOT / "outputs/artifact_extension"
OUT.mkdir(parents=True, exist_ok=True)

plt.rcParams.update(
    {
        "font.family": "serif",
        "font.size": 11,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "savefig.dpi": 300,
        "savefig.bbox": "tight",
    }
)


print("Build matched artifact profiles")
gaps, artifact_metrics = build_artifact_context_gap(CONSUMER, API, W6)
sample = overlap_sample(gaps, 0.05, 0.95)
sample.to_csv(OUT / "task_month_artifact_gaps.csv", index=False)


summary_rows = []
for date, month in sample.groupby("date_start"):
    cutoff = month["artifact_hellinger"].quantile(0.25)
    low_distance = month[month["artifact_hellinger"] <= cutoff]
    for estimand, frame, value, weight in [
        ("unadjusted equal task", month, "automation_gap", None),
        (
            "unadjusted wage bill",
            month,
            "automation_gap",
            "wage_bill_weight",
        ),
        (
            "mean artifact Hellinger distance",
            month,
            "artifact_hellinger",
            None,
        ),
        (
            "structured artifact difference",
            month,
            "structured_artifact_difference",
            None,
        ),
        (
            "artifact total variation",
            month,
            "artifact_total_variation",
            None,
        ),
        (
            "sharp context residual lower bound",
            month,
            "artifact_context_residual_lower",
            None,
        ),
        (
            "task share rejecting composition only",
            month,
            "artifact_composition_rejected_task",
            None,
        ),
        (
            "LP sharp context residual lower bound",
            month,
            "artifact_lp_context_residual_lower",
            None,
        ),
        (
            "LP task share above composition interval",
            month,
            "artifact_lp_above_interval",
            None,
        ),
        (
            "LP task share below composition interval",
            month,
            "artifact_lp_below_interval",
            None,
        ),
        (
            "minimum necessary within-artifact max gap",
            month,
            "artifact_minimum_within_platform_gap",
            None,
        ),
        (
            "share with necessary within-artifact gap above 5pp",
            month.assign(
                threshold=(
                    month["artifact_minimum_within_platform_gap"] > 0.05
                ).astype(float)
            ),
            "threshold",
            None,
        ),
        (
            "share with necessary within-artifact gap above 10pp",
            month.assign(
                threshold=(
                    month["artifact_minimum_within_platform_gap"] > 0.10
                ).astype(float)
            ),
            "threshold",
            None,
        ),
        (
            "share with necessary within-artifact gap above 20pp",
            month.assign(
                threshold=(
                    month["artifact_minimum_within_platform_gap"] > 0.20
                ).astype(float)
            ),
            "threshold",
            None,
        ),
        (
            "wage-weighted artifact total variation",
            month,
            "artifact_total_variation",
            "wage_bill_weight",
        ),
        (
            "wage-weighted sharp context residual lower bound",
            month,
            "artifact_context_residual_lower",
            "wage_bill_weight",
        ),
        (
            "wage-weighted LP sharp context residual lower bound",
            month,
            "artifact_lp_context_residual_lower",
            "wage_bill_weight",
        ),
        (
            "wage-weighted minimum necessary within-artifact max gap",
            month,
            "artifact_minimum_within_platform_gap",
            "wage_bill_weight",
        ),
        (
            "lowest-distance quartile equal task",
            low_distance,
            "automation_gap",
            None,
        ),
        (
            "lowest-distance quartile wage bill",
            low_distance,
            "automation_gap",
            "wage_bill_weight",
        ),
    ]:
        result = clustered_task_bootstrap_mean(
            frame,
            value,
            weight_col=weight,
        )
        summary_rows.append(
            {
                "date_start": date,
                "estimand": estimand,
                "distance_cutoff": (
                    cutoff if "lowest-distance" in estimand else np.nan
                ),
                **result,
            }
        )
    median_gap = clustered_task_bootstrap_quantile(
        month,
        "artifact_minimum_within_platform_gap",
    )
    summary_rows.append(
        {
            "date_start": date,
            "estimand": "median minimum necessary within-artifact max gap",
            "distance_cutoff": np.nan,
            **median_gap,
        }
    )
summary = pd.DataFrame(summary_rows)
summary.to_csv(OUT / "table_artifact_summary.csv", index=False)


def _interval(point: float, low: float, high: float) -> str:
    return f"{point * 100:.1f} [{low * 100:.1f}, {high * 100:.1f}]"


tv_rows = summary[
    summary["estimand"].isin(
        [
            "unadjusted equal task",
            "artifact total variation",
            "sharp context residual lower bound",
            "task share rejecting composition only",
            "unadjusted wage bill",
            "wage-weighted artifact total variation",
            "wage-weighted sharp context residual lower bound",
            "LP sharp context residual lower bound",
            "LP task share above composition interval",
            "LP task share below composition interval",
            "wage-weighted LP sharp context residual lower bound",
            "minimum necessary within-artifact max gap",
            "median minimum necessary within-artifact max gap",
            "share with necessary within-artifact gap above 5pp",
            "share with necessary within-artifact gap above 10pp",
            "share with necessary within-artifact gap above 20pp",
            "wage-weighted minimum necessary within-artifact max gap",
        ]
    )
].copy()
tv_rows.to_csv(OUT / "table_artifact_tv_bounds.csv", index=False)

tv_primary = summary[
    summary["estimand"].eq("sharp context residual lower bound")
]
tv_reject = bool(
    len(tv_primary) == 2
    and (tv_primary["estimate"] > 0).all()
    and (tv_primary["ci_low"] > 0).all()
)
(OUT / "artifact_tv_gate_verdict.json").write_text(
    json.dumps(
        {
            "protocol": (
                "papers/deployment_capital/ARTIFACT_TV_PROTOCOL.md"
            ),
            "composition_only_rejected_both_months": tv_reject,
            "causal_deployment_capital_claim_authorized": False,
        },
        indent=2,
    )
    + "\n"
)

lp_primary = summary[
    summary["estimand"].eq("LP sharp context residual lower bound")
]
lp_reject = bool(
    len(lp_primary) == 2
    and (lp_primary["estimate"] > 0).all()
    and (lp_primary["ci_low"] > 0).all()
)
(OUT / "artifact_lp_gate_verdict.json").write_text(
    json.dumps(
        {
            "protocol": (
                "papers/deployment_capital/ARTIFACT_LP_PROTOCOL.md"
            ),
            "composition_only_rejected_both_months": lp_reject,
            "causal_deployment_capital_claim_authorized": False,
        },
        indent=2,
    )
    + "\n"
)

sharp_table_lines = [
    r"\begin{tabular}{lcccc}",
    r"\toprule",
    (
        r"Month & Raw gap & TV residual bound & "
        r"Conditional LP bound & Necessary within-artifact gap \\"
    ),
    r"\midrule",
]
for date in sorted(sample["date_start"].unique()):
    rows = summary[summary["date_start"].eq(date)].set_index("estimand")
    raw = rows.loc["unadjusted equal task"]
    tv = rows.loc["sharp context residual lower bound"]
    lp = rows.loc["LP sharp context residual lower bound"]
    within = rows.loc["minimum necessary within-artifact max gap"]
    sharp_table_lines.append(
        f"{pd.Timestamp(date).strftime('%B')} & "
        f"{_interval(raw['estimate'], raw['ci_low'], raw['ci_high'])} & "
        f"{_interval(tv['estimate'], tv['ci_low'], tv['ci_high'])} & "
        f"{_interval(lp['estimate'], lp['ci_low'], lp['ci_high'])} & "
        f"{_interval(within['estimate'], within['ci_low'], within['ci_high'])} "
        + r"\\"
    )
sharp_table_lines.extend([r"\bottomrule", r"\end{tabular}"])
(OUT / "table_artifact_sharp_bounds.tex").write_text(
    "\n".join(sharp_table_lines) + "\n"
)


adjusted_rows = []
for variance_target in (0.80, 0.90, 0.95):
    result = fit_artifact_adjusted_gap(
        gaps,
        artifact_metrics,
        variance_target=variance_target,
    )
    for row in result.estimates.to_dict(orient="records"):
        adjusted_rows.append(
            {
                "specification": "all occupations",
                "variance_target": variance_target,
                "n_components": result.n_components,
                "explained_variance": result.explained_variance,
                "component_cap_binds": result.component_cap_binds,
                "n_observations": result.n_observations,
                "n_tasks": result.n_tasks,
                "partial_r_squared": result.partial_r_squared,
                **row,
            }
        )
for variance_target in (0.90, 0.95):
    result = fit_artifact_adjusted_gap(
        gaps,
        artifact_metrics,
        variance_target=variance_target,
        max_components=None,
    )
    for row in result.estimates.to_dict(orient="records"):
        adjusted_rows.append(
            {
                "specification": "uncapped post-estimation diagnostic",
                "variance_target": variance_target,
                "n_components": result.n_components,
                "explained_variance": result.explained_variance,
                "component_cap_binds": result.component_cap_binds,
                "n_observations": result.n_observations,
                "n_tasks": result.n_tasks,
                "partial_r_squared": result.partial_r_squared,
                **row,
            }
        )
computer_exclusion = fit_artifact_adjusted_gap(
    gaps,
    artifact_metrics,
    variance_target=0.90,
    exclude_computer_math=True,
)
for row in computer_exclusion.estimates.to_dict(orient="records"):
    adjusted_rows.append(
        {
            "specification": "exclude computer-mathematical",
            "variance_target": 0.90,
            "n_components": computer_exclusion.n_components,
            "explained_variance": computer_exclusion.explained_variance,
            "component_cap_binds": computer_exclusion.component_cap_binds,
            "n_observations": computer_exclusion.n_observations,
            "n_tasks": computer_exclusion.n_tasks,
            "partial_r_squared": computer_exclusion.partial_r_squared,
            **row,
        }
    )
adjusted = pd.DataFrame(adjusted_rows)
adjusted.to_csv(OUT / "table_artifact_adjusted_gaps.csv", index=False)


table_lines = [
    r"\begin{tabular}{lcccc}",
    r"\toprule",
    (
        r"Month & Raw gap & Similar-artifact quartile & "
        r"12-PC equal-profile & 95\% uncapped \\"
    ),
    r"\midrule",
]
for date in sorted(sample["date_start"].unique()):
    raw = summary[
        summary["date_start"].eq(date)
        & summary["estimand"].eq("unadjusted equal task")
    ].iloc[0]
    similar = summary[
        summary["date_start"].eq(date)
        & summary["estimand"].eq(
            "lowest-distance quartile equal task"
        )
    ].iloc[0]
    capped = adjusted[
        adjusted["date_start"].eq(date)
        & adjusted["specification"].eq("all occupations")
        & adjusted["variance_target"].eq(0.90)
    ].iloc[0]
    uncapped = adjusted[
        adjusted["date_start"].eq(date)
        & adjusted["specification"].eq(
            "uncapped post-estimation diagnostic"
        )
        & adjusted["variance_target"].eq(0.95)
    ].iloc[0]
    table_lines.append(
        f"{pd.Timestamp(date).strftime('%B')} & "
        f"{_interval(raw['estimate'], raw['ci_low'], raw['ci_high'])} & "
        f"{_interval(similar['estimate'], similar['ci_low'], similar['ci_high'])} & "
        f"{_interval(capped['coefficient'], capped['ci_low'], capped['ci_high'])} & "
        f"{_interval(uncapped['coefficient'], uncapped['ci_low'], uncapped['ci_high'])} "
        + r"\\"
    )
table_lines.extend([r"\bottomrule", r"\end{tabular}"])
(OUT / "table_artifact_extension.tex").write_text(
    "\n".join(table_lines) + "\n"
)


primary_adjusted = adjusted[
    adjusted["specification"].eq("all occupations")
    & adjusted["variance_target"].eq(0.90)
]
low_quartile = summary[
    summary["estimand"].eq("lowest-distance quartile equal task")
]
artifact_explanation = bool(
    primary_adjusted["partial_r_squared"].min() >= 0.50
    and (primary_adjusted["coefficient"] < 0.15).all()
)
context_beyond_artifacts = bool(
    (primary_adjusted["coefficient"] > 0.20).all()
    and (primary_adjusted["ci_low"] > 0).all()
    and (low_quartile["estimate"] > 0.20).all()
    and (low_quartile["ci_low"] > 0).all()
)
verdict = {
    "protocol": (
        "papers/deployment_capital/ARTIFACT_EXTENSION_PROTOCOL.md"
    ),
    "artifact_metric_count": len(artifact_metrics),
    "artifact_composition_explanation_gate": artifact_explanation,
    "context_beyond_artifacts_gate": context_beyond_artifacts,
    "result_branch": (
        "artifact composition explains the platform gap"
        if artifact_explanation
        else "platform context gap persists beyond artifact composition"
        if context_beyond_artifacts
        else "mixed artifact-composition result"
    ),
    "causal_mediation_claim_authorized": False,
}
(OUT / "artifact_gate_verdict.json").write_text(
    json.dumps(verdict, indent=2) + "\n"
)


print("Build figures")
fig, axes = plt.subplots(1, 2, figsize=(10.5, 4.2), sharey=True)
colors = {"2026-04-01": "#2A6F97", "2026-05-01": "#D97706"}
for axis, (date, month) in zip(axes, sample.groupby("date_start")):
    axis.scatter(
        month["artifact_hellinger"],
        month["automation_gap"] * 100,
        s=12,
        alpha=0.25,
        color=colors[date],
        edgecolors="none",
    )
    bins = pd.qcut(
        month["artifact_hellinger"],
        q=10,
        duplicates="drop",
    )
    binned = month.groupby(bins, observed=True).agg(
        distance=("artifact_hellinger", "mean"),
        gap=("automation_gap", "mean"),
    )
    axis.plot(
        binned["distance"],
        binned["gap"] * 100,
        "o-",
        color="#172B4D",
        linewidth=1.5,
    )
    axis.axhline(0, color="0.5", linewidth=0.8)
    axis.set(
        title=pd.Timestamp(date).strftime("%B %Y"),
        xlabel="API-consumer artifact Hellinger distance",
    )
axes[0].set_ylabel("API-consumer automation gap (percentage points)")
fig.suptitle("The automation gap persists when artifact profiles are similar")
fig.tight_layout()
fig.savefig(OUT / "fig_gap_by_artifact_distance.png")
fig.savefig(OUT / "fig_gap_by_artifact_distance.pdf")
plt.close(fig)


artifact_difference_rows = []
for metric in artifact_metrics:
    for date, month in sample.groupby("date_start"):
        artifact_difference_rows.append(
            {
                "date_start": date,
                "artifact": metric.removeprefix("artifact_").removesuffix(
                    "_pct"
                ),
                "difference": (
                    month[f"share__{metric}_api"]
                    - month[f"share__{metric}_consumer"]
                ).mean(),
            }
        )
artifact_differences = pd.DataFrame(artifact_difference_rows)
artifact_differences.to_csv(
    OUT / "table_artifact_profile_differences.csv", index=False
)
ranking = (
    artifact_differences.assign(
        magnitude=lambda data: data["difference"].abs()
    )
    .groupby("artifact", as_index=False)["magnitude"]
    .mean()
    .nlargest(12, "magnitude")["artifact"]
)
plot_data = artifact_differences[
    artifact_differences["artifact"].isin(ranking)
].pivot(index="artifact", columns="date_start", values="difference")
plot_data = plot_data.loc[
    plot_data.abs().mean(axis=1).sort_values().index
]
fig, ax = plt.subplots(figsize=(8.5, 5.6))
y = np.arange(len(plot_data))
width = 0.36
for index, date in enumerate(plot_data.columns):
    ax.barh(
        y + (index - 0.5) * width,
        plot_data[date] * 100,
        height=width,
        color=colors[date],
        label=pd.Timestamp(date).strftime("%B 2026"),
    )
ax.axvline(0, color="black", linewidth=0.8)
ax.set(
    yticks=y,
    yticklabels=[label.replace("_", " ") for label in plot_data.index],
    xlabel="API minus consumer artifact share (percentage points)",
    title="Largest same-task artifact-profile differences",
)
ax.legend(frameon=False)
fig.tight_layout()
fig.savefig(OUT / "fig_artifact_profile_differences.png")
fig.savefig(OUT / "fig_artifact_profile_differences.pdf")
plt.close(fig)


print(json.dumps(verdict, indent=2))
print("\nSummary estimates")
print(summary.to_string(index=False))
print("\nArtifact-adjusted estimates")
print(adjusted.to_string(index=False))
