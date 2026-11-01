import numpy as np
import pandas as pd

from src.artifact_context import (
    build_artifact_context_gap,
    composition_only_api_bounds,
    extract_artifact_task_context,
    fit_artifact_adjusted_gap,
    minimum_within_artifact_platform_gap,
)


def _monthly_artifact_rows(platform_shift=0):
    rows = []
    for task_id, task, usage, automation, code_share in [
        ("1", "Task one.", 60, 20, 30),
        ("2", "Task two.", 40, 40, 70),
    ]:
        automation += platform_shift
        metrics = {
            "pct": usage,
            "collaboration_bucket_automation_pct": automation,
            "collaboration_bucket_augmentation_pct": 100 - automation,
            "artifact_code_fix_or_debug_pct": code_share,
            "artifact_explanation_or_answer_pct": 100 - code_share,
        }
        for metric, value in metrics.items():
            rows.append(
                {
                    "date_start": "2026-05-01",
                    "date_end": "2026-06-01",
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


def _w6():
    return pd.DataFrame(
        {
            "task_id": [1.0, 2.0],
            "soc": ["15-0000", "11-0000"],
            "importance": [1.0, 1.0],
            "hourly_wage": [20.0, 10.0],
            "employment": [100.0, 100.0],
        }
    )


def test_artifact_extraction_closes_composition():
    result = extract_artifact_task_context(_monthly_artifact_rows())
    artifact_columns = [
        column for column in result if column.startswith("share__")
    ]
    assert np.allclose(result[artifact_columns].sum(axis=1), 1)
    assert np.allclose(
        result["structured_artifact_share"].sort_values(), [0.3, 0.7]
    )


def test_identical_artifact_profiles_have_zero_hellinger_distance():
    gaps, artifacts = build_artifact_context_gap(
        _monthly_artifact_rows(),
        _monthly_artifact_rows(platform_shift=10),
        _w6(),
    )
    assert len(artifacts) == 2
    assert np.allclose(gaps["artifact_hellinger"], 0)
    assert np.allclose(gaps["artifact_total_variation"], 0)
    assert np.allclose(gaps["automation_gap"], 0.1)
    assert np.allclose(gaps["artifact_context_residual_lower"], 0.1)
    assert np.allclose(gaps["artifact_composition_rejected_task"], 1)
    assert gaps.set_index("task_id").loc["1", "computer_math"]


def test_total_variation_is_sharp_composition_bound():
    consumer = _monthly_artifact_rows()
    api = _monthly_artifact_rows(platform_shift=10)
    api.loc[
        api["metric_id"].eq("artifact_code_fix_or_debug_pct")
        & api["node_external_id"].eq("1"),
        "value",
    ] = 50
    api.loc[
        api["metric_id"].eq("artifact_explanation_or_answer_pct")
        & api["node_external_id"].eq("1"),
        "value",
    ] = 50
    gaps, _ = build_artifact_context_gap(consumer, api, _w6())
    first = gaps.set_index("task_id").loc["1"]
    assert np.isclose(first["artifact_total_variation"], 0.2)
    assert np.isclose(first["artifact_context_residual_lower"], -0.1)
    assert first["artifact_composition_rejected_task"] == 0


def test_conditional_composition_bounds_are_sharp():
    lower, upper = composition_only_api_bounds(
        np.array([0.5, 0.5]),
        np.array([0.75, 0.25]),
        0.4,
    )
    assert np.isclose(lower, 0.2)
    assert np.isclose(upper, 0.6)

    same_lower, same_upper = composition_only_api_bounds(
        np.array([0.3, 0.7]),
        np.array([0.3, 0.7]),
        0.4,
    )
    assert np.isclose(same_lower, 0.4)
    assert np.isclose(same_upper, 0.4)


def test_minimum_within_artifact_gap():
    gap = minimum_within_artifact_platform_gap(
        np.array([0.3, 0.7]),
        np.array([0.3, 0.7]),
        0.4,
        0.5,
    )
    assert np.isclose(gap, 0.1)

    composition_only = minimum_within_artifact_platform_gap(
        np.array([0.5, 0.5]),
        np.array([0.75, 0.25]),
        0.4,
        0.6,
    )
    assert np.isclose(composition_only, 0)


def test_pca_adjustment_recovers_constant_gap():
    rows = []
    for date_index, date in enumerate(["2026-04-01", "2026-05-01"]):
        for task in range(20):
            consumer = 0.1 + 0.8 * task / 19
            api = np.clip(consumer + (task - 9.5) / 100, 0.01, 0.99)
            rows.append(
                {
                    "date_start": date,
                    "task_id": str(task),
                    "platform_tilt": 0.5,
                    "automation_gap": 0.3 + 0.02 * date_index,
                    "computer_math": False,
                    "share__artifact_a_pct_consumer": consumer,
                    "share__artifact_b_pct_consumer": 1 - consumer,
                    "share__artifact_a_pct_api": api,
                    "share__artifact_b_pct_api": 1 - api,
                }
            )
    result = fit_artifact_adjusted_gap(
        pd.DataFrame(rows),
        ["artifact_a_pct", "artifact_b_pct"],
        variance_target=0.9,
    )
    estimates = result.estimates.set_index("date_start")
    assert np.isclose(
        estimates.loc["2026-04-01", "coefficient"], 0.3, atol=1e-8
    )
    assert np.isclose(
        estimates.loc["2026-05-01", "coefficient"], 0.32, atol=1e-8
    )
