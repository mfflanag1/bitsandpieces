#!/usr/bin/env python3
"""Decompose the aggregate integrated-TFP slowdown into growth and Domar weights.

This is a descriptive two-period Shapley decomposition using the current
BEA--BLS ILPA industry panel.  It asks whether fast sectors became less visible
because their gross-output-to-value-added weights fell.  It does not identify
CES demand, new-use creation, quality error, markups, or a causal mechanism.
"""

from __future__ import annotations

import json
from pathlib import Path

import pandas as pd


ROOT = Path(__file__).resolve().parents[1]
PANEL = ROOT / "data" / "processed" / "industry_panel_detailed.csv"
PUBLISHED = ROOT / "data" / "processed" / "aggregate_va_contributions.csv"
TABLES = ROOT / "outputs" / "tables"
PRE = (1998, 2004)
POST = (2005, 2019)


def prepare_domar_panel(panel_path: Path = PANEL) -> pd.DataFrame:
    panel = pd.read_csv(panel_path)
    aggregate_va = panel.groupby("year")["value_added_nominal"].transform("sum")
    panel["domar_weight_end_year"] = panel["gross_output_nominal"] / aggregate_va
    panel["domar_weight"] = (
        panel["domar_weight_end_year"]
        + panel.groupby("ilpa_code")["domar_weight_end_year"].shift()
    ) / 2
    return panel.loc[panel["year"] >= 1998].copy()


def period_statistics(
    panel: pd.DataFrame, start: int, end: int
) -> tuple[pd.DataFrame, float]:
    sample = panel.loc[panel["year"].between(start, end)].copy()
    stats = (
        sample.groupby(["ilpa_code", "industry_name"], as_index=False)
        .agg(
            mean_domar_weight=("domar_weight", "mean"),
            mean_industry_tfp_growth=("g_integrated_tfp", "mean"),
        )
    )
    annual_actual = (
        sample.assign(
            contribution=sample["domar_weight"] * sample["g_integrated_tfp"]
        )
        .groupby("year")["contribution"]
        .sum()
    )
    mean_of_products = float(annual_actual.mean())
    product_of_means = float(
        (
            stats["mean_domar_weight"]
            * stats["mean_industry_tfp_growth"]
        ).sum()
    )
    within_period_covariance = mean_of_products - product_of_means
    return stats, within_period_covariance


def decompose_visibility(
    panel_path: Path = PANEL,
) -> tuple[pd.DataFrame, pd.DataFrame, dict[str, float | str]]:
    panel = prepare_domar_panel(panel_path)
    pre, covariance_pre = period_statistics(panel, *PRE)
    post, covariance_post = period_statistics(panel, *POST)
    sector = pre.merge(
        post,
        on=["ilpa_code", "industry_name"],
        suffixes=("_pre", "_post"),
        validate="one_to_one",
    )
    sector["within_industry_growth_effect_pp"] = (
        0.5
        * (
            sector["mean_domar_weight_pre"]
            + sector["mean_domar_weight_post"]
        )
        * (
            sector["mean_industry_tfp_growth_pre"]
            - sector["mean_industry_tfp_growth_post"]
        )
    )
    sector["domar_weight_effect_pp"] = (
        0.5
        * (
            sector["mean_industry_tfp_growth_pre"]
            + sector["mean_industry_tfp_growth_post"]
        )
        * (
            sector["mean_domar_weight_pre"]
            - sector["mean_domar_weight_post"]
        )
    )

    annual_actual = (
        panel.assign(
            contribution=panel["domar_weight"] * panel["g_integrated_tfp"]
        )
        .groupby("year")["contribution"]
        .sum()
    )
    actual_pre = float(annual_actual.loc[PRE[0] : PRE[1]].mean())
    actual_post = float(annual_actual.loc[POST[0] : POST[1]].mean())
    actual_slowdown = actual_pre - actual_post
    within_effect = float(sector["within_industry_growth_effect_pp"].sum())
    weight_effect = float(sector["domar_weight_effect_pp"].sum())
    covariance_effect = covariance_pre - covariance_post

    reference_schemes: dict[str, pd.Series] = {
        "1998": panel.loc[panel["year"] == 1998].set_index("ilpa_code")[
            "domar_weight"
        ],
        "2001": panel.loc[panel["year"] == 2001].set_index("ilpa_code")[
            "domar_weight"
        ],
        "2004": panel.loc[panel["year"] == 2004].set_index("ilpa_code")[
            "domar_weight"
        ],
        "preperiod_mean": pre.set_index("ilpa_code")["mean_domar_weight"],
    }
    sensitivity_rows: list[dict[str, float | str]] = []
    for label, weights in reference_schemes.items():
        counterfactual = (
            panel["g_integrated_tfp"] * panel["ilpa_code"].map(weights)
        )
        cf_annual = counterfactual.groupby(panel["year"]).sum()
        cf_pre = float(cf_annual.loc[PRE[0] : PRE[1]].mean())
        cf_post = float(cf_annual.loc[POST[0] : POST[1]].mean())
        cf_slowdown = cf_pre - cf_post
        sensitivity_rows.append(
            {
                "reference_weight_scheme": label,
                "actual_tfp_slowdown_pp": actual_slowdown,
                "fixed_weight_tfp_slowdown_pp": cf_slowdown,
                "actual_minus_fixed_slowdown_pp": (
                    actual_slowdown - cf_slowdown
                ),
                "share_of_actual_slowdown_pct": (
                    100 * (actual_slowdown - cf_slowdown) / actual_slowdown
                ),
            }
        )
    sensitivity = pd.DataFrame(sensitivity_rows)

    largest_weight = sector.sort_values(
        "domar_weight_effect_pp", ascending=False
    ).iloc[0]
    summary: dict[str, float | str] = {
        "claim_ceiling": (
            "descriptive current-vintage Domar-weight decomposition; "
            "not causal and not a CES estimate"
        ),
        "preperiod": f"{PRE[0]}-{PRE[1]}",
        "postperiod": f"{POST[0]}-{POST[1]}",
        "mean_integrated_tfp_contribution_pre_pp": actual_pre,
        "mean_integrated_tfp_contribution_post_pp": actual_post,
        "integrated_tfp_slowdown_pp": actual_slowdown,
        "within_industry_growth_effect_pp": within_effect,
        "within_industry_growth_share_pct": 100 * within_effect / actual_slowdown,
        "domar_weight_effect_pp": weight_effect,
        "domar_weight_effect_share_pct": 100 * weight_effect / actual_slowdown,
        "within_period_covariance_effect_pp": covariance_effect,
        "within_period_covariance_share_pct": (
            100 * covariance_effect / actual_slowdown
        ),
        "decomposition_identity_gap_pp": (
            actual_slowdown
            - within_effect
            - weight_effect
            - covariance_effect
        ),
        "largest_positive_weight_effect_industry": str(
            largest_weight["industry_name"]
        ),
        "largest_positive_weight_effect_pp": float(
            largest_weight["domar_weight_effect_pp"]
        ),
    }
    return sector, sensitivity, summary


def published_reconstruction_gap(
    panel_path: Path = PANEL, published_path: Path = PUBLISHED
) -> float:
    panel = prepare_domar_panel(panel_path)
    reconstructed = (
        panel.assign(
            contribution=panel["domar_weight"] * panel["g_integrated_tfp"]
        )
        .groupby("year")["contribution"]
        .sum()
    )
    published = pd.read_csv(published_path)
    published = published.loc[
        (published["scope"] == "published_aggregate")
        & (published["component_id"] == "integrated_tfp")
    ].set_index("year")["contribution_pp"]
    common = reconstructed.index.intersection(published.index)
    return float((reconstructed.loc[common] - published.loc[common]).abs().max())


def main() -> None:
    TABLES.mkdir(parents=True, exist_ok=True)
    sector, sensitivity, summary = decompose_visibility()
    summary["maximum_annual_published_reconstruction_gap_pp"] = (
        published_reconstruction_gap()
    )
    sector.to_csv(
        TABLES / "innovation_visibility_sector_decomposition.csv", index=False
    )
    sensitivity.to_csv(
        TABLES / "innovation_visibility_weight_sensitivity.csv", index=False
    )
    (TABLES / "innovation_visibility_summary.json").write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n"
    )
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
