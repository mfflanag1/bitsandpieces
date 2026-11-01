import numpy as np
import pandas as pd

from src.deployment_capital import (
    bootstrap_gap,
    build_external_task_id_weights,
    build_external_task_weights,
    build_legacy_context_gap,
    build_monthly_context_gap,
    extract_legacy_task_context,
    extract_monthly_task_context,
    fit_hatch_interaction,
    load_hatch_growth,
    overlap_sample,
    registered_hatch_sample,
)


def _legacy_rows(platform_gap=0):
    rows = []
    for task, base in [("Task one.", 20), ("Task two.", 40)]:
        auto = base + platform_gap
        for mode, value in [
            ("directive", auto),
            ("feedback loop", 0),
            ("task iteration", 100 - auto),
            ("validation", 0),
            ("learning", 0),
        ]:
            rows.append(
                {
                    "geography": "global",
                    "facet": "onet_task::collaboration",
                    "variable": "onet_task_collaboration_count",
                    "cluster_name": f"{task}::{mode}",
                    "value": value,
                }
            )
        for facet, variable, value in [
            (
                "onet_task::human_only_time",
                "onet_task_human_only_time_mean",
                2,
            ),
            (
                "onet_task::human_education_years",
                "onet_task_human_education_years_mean",
                14,
            ),
        ]:
            rows.append(
                {
                    "geography": "global",
                    "facet": facet,
                    "variable": variable,
                    "cluster_name": task,
                    "value": value,
                }
            )
        for answer, value in [("yes", 8), ("no", 2)]:
            rows.append(
                {
                    "geography": "global",
                    "facet": "onet_task::task_success",
                    "variable": "onet_task_task_success_count",
                    "cluster_name": f"{task}::{answer}",
                    "value": value,
                }
            )
    return pd.DataFrame(rows)


def _w6():
    return pd.DataFrame(
        {
            "task_norm": ["task one", "task two"],
            "task_id": [1.0, 2.0],
            "soc": ["11-1111", "11-1111"],
            "importance": [1.0, 3.0],
            "hourly_wage": [10.0, 20.0],
            "employment": [100.0, 100.0],
        }
    )


def test_extract_legacy_context_uses_classified_denominator():
    rows = _legacy_rows()
    rows.loc[len(rows)] = {
        "geography": "global",
        "facet": "onet_task::collaboration",
        "variable": "onet_task_collaboration_count",
        "cluster_name": "Task one.::not_classified",
        "value": 1000,
    }
    result = extract_legacy_task_context(rows).set_index("task_norm")
    assert np.isclose(result.loc["task one", "auto_share"], 0.2)
    assert np.isclose(result.loc["task one", "task_success"], 0.8)


def test_external_weights_do_not_use_platform_traffic():
    result = build_external_task_weights(_w6()).set_index("task_norm")
    assert np.isclose(result["wage_bill_weight"].sum(), 1)
    assert result.loc["task two", "wage_bill_weight"] > result.loc[
        "task one", "wage_bill_weight"
    ]
    by_id = build_external_task_id_weights(_w6())
    assert by_id["task_id"].tolist() == ["1", "2"]
    assert np.isclose(by_id["wage_bill_weight"].sum(), 1)


def test_same_task_gap_and_overlap_are_exact():
    result = build_legacy_context_gap(
        _legacy_rows(), _legacy_rows(platform_gap=10), _w6()
    )
    assert len(result) == 2
    assert np.allclose(result["automation_gap"], 0.1)
    assert len(overlap_sample(result, 0.05, 0.95)) == 2


def test_bootstrap_constant_gap_has_degenerate_interval():
    frame = pd.DataFrame(
        {"automation_gap": [0.2, 0.2, 0.2], "weight": [1, 2, 3]}
    )
    result = bootstrap_gap(frame, "weight", draws=99)
    assert np.isclose(result.estimate, 0.2)
    assert np.isclose(result.ci_low, 0.2)
    assert np.isclose(result.ci_high, 0.2)


def _monthly_rows(automation_shift=0):
    rows = []
    for task_id, task, usage, automation in [
        ("1", "Task one.", 60, 20),
        ("2", "Task two.", 40, 40),
    ]:
        automation += automation_shift
        for metric, value in [
            ("pct", usage),
            ("collaboration_bucket_automation_pct", automation),
            ("collaboration_bucket_augmentation_pct", 100 - automation),
            ("human_only_time_mean", 2),
            ("human_education_years_mean", 14),
        ]:
            rows.append(
                {
                    "date_start": "2026-05-01",
                    "date_end": "2026-05-31",
                    "geo_id": "GLOBAL",
                    "geo_level": "global",
                    "category_name": "onet",
                    "hierarchy_level": 0,
                    "metric_id": metric,
                    "value": value,
                    "node_name": task,
                    "node_external_id": task_id,
                }
            )
    return pd.DataFrame(rows)


def test_monthly_schema_builds_same_task_gap_and_external_weights():
    extracted = extract_monthly_task_context(_monthly_rows())
    assert np.allclose(extracted["usage"].sort_values(), [0.4, 0.6])
    result = build_monthly_context_gap(
        _monthly_rows(), _monthly_rows(automation_shift=10), _w6()
    )
    assert len(result) == 2
    assert np.allclose(result["automation_gap"], 0.1)
    assert np.isclose(result["wage_bill_weight"].sum(), 1)


def _synthetic_hatch():
    rng = np.random.default_rng(7)
    rows = []
    for country_index in range(12):
        for technology_index in range(8):
            capacity = (
                (country_index - 5.5) / 4
                + 0.15 * technology_index
                + rng.normal(0, 0.1)
            )
            friction = technology_index / 7
            rows.append(
                {
                    "technology": f"T{technology_index}",
                    "country": f"C{country_index}",
                    "Logistic Fit": (
                        0.2 + 0.04 * capacity * friction
                        + rng.normal(0, 0.003)
                    ),
                    "logistic goodness": 0.99,
                    "Capacity_Average": capacity,
                    "Need for Customization": (
                        "Customized [3]" if friction > 0.6
                        else "Mass-customized [2]" if friction > 0.3
                        else "Standardized [1]"
                    ),
                    "Complexity": (
                        "Complex [3]" if friction > 0.6
                        else "Design-Intensive [2]" if friction > 0.3
                        else "Simple [1]"
                    ),
                    "Granularity Numerical": np.exp(friction),
                    "dem": (
                        "Democracy" if country_index % 2
                        else "Not Democracy"
                    ),
                    "Number of Points": 20 + technology_index,
                    "Category Type": (
                        "Digitalization" if technology_index < 4
                        else "Infrastructure"
                    ),
                }
            )
    return pd.DataFrame(rows)


def test_hatch_filter_and_interaction_recover_positive_complementarity():
    data = load_hatch_growth(_synthetic_hatch())
    sample = registered_hatch_sample(data, "complexity")
    result = fit_hatch_interaction(sample)
    assert result["n_obs"] == 96
    assert result["coefficient"] > 0
    assert result["p_value"] < 0.05


def test_hatch_country_fe_and_democracy_robustness_both_run():
    data = load_hatch_growth(_synthetic_hatch())
    sample = registered_hatch_sample(data, "complexity")
    with_country_fe = fit_hatch_interaction(sample)
    without_country_fe = fit_hatch_interaction(
        sample, country_fixed_effects=False
    )
    assert with_country_fe["country_fixed_effects"] is True
    assert without_country_fe["country_fixed_effects"] is False
