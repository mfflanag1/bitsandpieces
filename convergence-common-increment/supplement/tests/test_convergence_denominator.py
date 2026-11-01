import numpy as np
import pandas as pd
import pytest

from src.convergence_denominator import (
    bootstrap_decomposition,
    bridge_pwt_levels,
    common_country_sample,
    decompose_endpoints,
    denominator_decomposition,
    grouped_slope_decomposition,
    ols_slope,
    summarize_bootstrap,
)


def test_common_absolute_increment_generates_mechanical_convergence():
    rows = []
    for country, initial in zip(list("ABCDE"), [1, 2, 3, 4, 5]):
        rows.extend(
            [{"country": country, "year": 2000, "tfp": initial},
             {"country": country, "year": 2010, "tfp": initial + 1}]
        )
    countries, stats = denominator_decomposition(pd.DataFrame(rows), 2000, 2010)
    assert stats["actual_beta"] < 0
    assert np.isclose(stats["actual_beta"], stats["denominator_beta"])
    assert np.allclose(countries["residual_log_growth"], 0)
    assert np.isclose(stats["denominator_share_of_negative_beta"], 1)


def test_pwt_bridge_preserves_growth_and_anchors_levels():
    panel = pd.DataFrame({
        "country": ["A", "A", "B", "B"], "year": [2000, 2010, 2000, 2010],
        "tfp": [2.0, 3.0, 4.0, 4.4], "tfp_cross": [0.5, 0.7, 1.0, 1.1]
    })
    out = bridge_pwt_levels(panel, 2000)
    initial = out[out.year.eq(2000)].set_index("country")["level"]
    assert initial.to_dict() == {"A": 0.5, "B": 1.0}
    ratios = out.pivot(index="country", columns="year", values="level")
    assert np.isclose(ratios.loc["A", 2010] / ratios.loc["A", 2000], 1.5)


def test_pwt_bridge_supports_welfare_anchor():
    panel = pd.DataFrame({
        "country": ["A", "A"], "year": [2000, 2010],
        "tfp_welfare": [4.0, 5.0], "tfp_welfare_cross": [0.8, 1.0],
    })
    out = bridge_pwt_levels(
        panel, 2000, time_series_column="tfp_welfare",
        cross_section_column="tfp_welfare_cross", output_column="welfare_level",
    )
    assert np.isclose(out.loc[out.year.eq(2000), "welfare_level"].iat[0], 0.8)
    assert np.isclose(out.loc[out.year.eq(2010), "welfare_level"].iat[0], 1.0)


def test_bootstrap_reports_probability_and_intervals():
    rows = []
    for country, initial in zip(list("ABCDEFGH"), np.linspace(1, 4, 8)):
        rows.extend([
            {"country": country, "year": 2000, "tfp": initial},
            {"country": country, "year": 2010, "tfp": initial + 1},
        ])
    draws = bootstrap_decomposition(pd.DataFrame(rows), 2000, 2010, draws=199)
    summary = summarize_bootstrap(draws)
    assert summary["successful_draws"] == 199
    assert summary["prob_denominator_share_ge_half"] == 1.0
    assert summary["residual_beta_p50"] == pytest.approx(0, abs=1e-10)


def test_robust_increment_estimators_limit_outlier_influence():
    endpoints = pd.DataFrame({
        "country": list("ABCDEF"),
        "initial_level": [1, 2, 3, 4, 5, 6],
        "final_level": [2, 3, 4, 5, 6, 106],
    })
    _, mean = decompose_endpoints(endpoints, years=10, increment_method="mean")
    _, median = decompose_endpoints(endpoints, years=10, increment_method="median")
    assert mean["benchmark_absolute_increment"] > median["benchmark_absolute_increment"]
    assert median["benchmark_absolute_increment"] == pytest.approx(0.1)


def test_conditional_coefficients_preserve_exact_beta_identity():
    endpoints = pd.DataFrame({
        "country": list("ABCDEFGH"),
        "initial_level": np.linspace(1, 4, 8),
        "final_level": np.linspace(2, 5.4, 8),
        "human_capital": np.linspace(1.5, 3.2, 8) ** 2,
    })
    _, stats = decompose_endpoints(
        endpoints, years=10, control_columns=["human_capital"]
    )
    assert stats["actual_beta"] == pytest.approx(
        stats["denominator_beta"] + stats["residual_beta"]
    )
    assert stats["controls"] == "human_capital"


def test_common_country_sample_requires_all_endpoints_and_columns():
    panel = pd.DataFrame({
        "country": ["A", "A", "A", "B", "B", "B"],
        "year": [2000, 2010, 2020] * 2,
        "tfp": [1, 2, 3, 1, np.nan, 3],
        "anchor": [1, 1, 1, 1, 1, 1],
    })
    assert common_country_sample(
        panel, [2000, 2010, 2020], columns=["tfp", "anchor"]
    ) == ["A"]


def test_grouped_slope_decomposition_is_exact_and_separates_channels():
    frame = pd.DataFrame({
        "group": ["core"] * 4 + ["entrant"] * 4,
        "x": [1, 2, 3, 4, 5, 6, 7, 8],
        "y": [1, 2, 3, 4, 8, 7, 6, 5],
    })
    components, stats = grouped_slope_decomposition(
        frame, outcome_column="y", x_column="x", group_column="group"
    )
    slope, _ = ols_slope(frame["y"], frame["x"])
    assert stats["pooled_slope"] == pytest.approx(slope)
    assert components["beta_contribution"].sum() == pytest.approx(slope)
    assert stats["identity_error"] == pytest.approx(0, abs=1e-14)
    assert set(components["channel"]) == {"within", "between"}
    assert components["denominator_share"].sum() == pytest.approx(1)
