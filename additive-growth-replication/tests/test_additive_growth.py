"""Tests for the Project Zero additive-growth state-space benchmark."""

import numpy as np
import pandas as pd

from src.additive_growth import (
    compare_predictive_performance,
    compare_recursive_performance,
    fit_state_space,
    prepare_annual_series,
)


def _additive_series(seed=4, noise=0.003):
    rng = np.random.default_rng(seed)
    years = np.arange(1900, 2021)
    values = 1.0 + 0.025 * (years - years[0]) + rng.normal(0, noise, len(years))
    return pd.Series(values, index=years, name="additive")


def _geometric_series(seed=7, noise=0.002):
    rng = np.random.default_rng(seed)
    years = np.arange(1900, 2021)
    values = np.exp(0.018 * (years - years[0]))
    values *= np.exp(rng.normal(0, noise, len(years)))
    return pd.Series(values, index=years, name="geometric")


def test_prepare_annual_series_normalizes_and_marks_omissions():
    series = pd.Series([2.0, 2.1, 2.2], index=[2000, 2002, 2003])
    prepared = prepare_annual_series(series, omit_years=(2002,))
    assert prepared.loc[2000] == 1.0
    assert np.isnan(prepared.loc[2001])
    assert np.isnan(prepared.loc[2002])
    assert prepared.loc[2003] == 1.1


def test_additive_data_favor_additive_model():
    result = compare_predictive_performance(_additive_series(), horizon=10)
    assert result.additive_rmse < result.geometric_rmse
    assert result.cumulative_log_bayes_factor > 0


def test_geometric_data_favor_geometric_model():
    result = compare_predictive_performance(_geometric_series(), horizon=10)
    assert result.geometric_rmse < result.additive_rmse
    assert result.cumulative_log_bayes_factor < 0


def test_filter_handles_internal_missing_years():
    series = _additive_series()
    series.loc[1942:1946] = np.nan
    fit = fit_state_space(series, "additive")
    assert fit.converged
    assert np.isfinite(fit.log_likelihood)
    assert fit.sigma_level > 0
    assert fit.sigma_trend > 0
    assert np.isfinite(fit.filtered_state[-1]).all()


def test_forecast_scores_are_finite():
    result = compare_predictive_performance(_additive_series(noise=0.01), horizon=15)
    columns = [
        "additive_log_score",
        "geometric_log_score",
        "log_bayes_increment",
    ]
    assert np.isfinite(result.scores[columns].to_numpy()).all()


def test_recursive_comparison_uses_only_available_history():
    short = _additive_series().loc[1900:1959]
    result = compare_recursive_performance(
        short, horizon=5, min_train_observations=50
    )
    assert result.scores["origin_year"].min() == 1949
    assert result.scores["target_year"].max() <= 1959
    assert np.isfinite(result.cumulative_log_bayes_factor)
