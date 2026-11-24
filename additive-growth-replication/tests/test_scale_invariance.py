"""The relative prior makes the log Bayes factor invariant to the data's units."""

import numpy as np
import pandas as pd
import pytest

from src.additive_growth import compare_predictive_performance, compare_recursive_performance


def _series() -> pd.Series:
    rng = np.random.default_rng(7)
    years = np.arange(1950, 2020)
    level = 1.0 + 0.015 * np.arange(len(years)) + np.cumsum(rng.normal(0, 0.01, len(years)))
    return pd.Series(level, index=years)


@pytest.mark.parametrize("factor", [0.01, 100.0, 1234.5])
def test_relative_prior_is_scale_invariant(factor):
    base = compare_predictive_performance(_series(), horizon=5)
    scaled = compare_predictive_performance(_series() * factor, horizon=5)
    assert scaled.cumulative_log_bayes_factor == pytest.approx(
        base.cumulative_log_bayes_factor, abs=1e-3
    )


def test_recursive_relative_prior_is_scale_invariant():
    base = compare_recursive_performance(_series(), horizon=5, min_train_observations=30)
    scaled = compare_recursive_performance(
        _series() * 100.0, horizon=5, min_train_observations=30
    )
    assert scaled.cumulative_log_bayes_factor == pytest.approx(
        base.cumulative_log_bayes_factor, abs=1e-3
    )


def test_absolute_prior_reproduces_the_scale_dependence():
    base = compare_predictive_performance(_series(), horizon=5, prior="absolute")
    scaled = compare_predictive_performance(_series() * 100.0, horizon=5, prior="absolute")
    assert abs(scaled.cumulative_log_bayes_factor - base.cumulative_log_bayes_factor) > 0.1


def test_modes_agree_when_first_level_is_one():
    series = _series() / _series().iloc[0]
    relative = compare_predictive_performance(series, horizon=5)
    absolute = compare_predictive_performance(series, horizon=5, prior="absolute")
    assert relative.cumulative_log_bayes_factor == pytest.approx(
        absolute.cumulative_log_bayes_factor, abs=1e-9
    )
