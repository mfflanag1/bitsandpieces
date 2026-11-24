"""Tests for strictly recursive vintage model selection.

These exercise recursion discipline and the selection algebra.  They do not
assert on real vintage values, which belong to the output artifacts.
"""

import numpy as np
import pandas as pd
import pytest

from src.additive_growth import compare_recursive_performance
from src.recursive_vintages import (
    durable_selection_vintage,
    path_from_panel,
    recursive_selection_path,
    selected_additive,
    selection_runs,
    threshold_sensitivity,
    vintage_origin_panel,
)


HORIZON = 3
MIN_TRAIN = 30


def _synthetic_vintages() -> pd.DataFrame:
    """Three quarterly vintages of a slowly growing quarterly index."""

    observations = pd.period_range("1960Q1", "2005Q4", freq="Q")
    steps = np.arange(len(observations), dtype=float)
    base = 100.0 + 0.4 * steps + 0.0004 * steps**2 + np.cos(steps / 5.0)
    columns = {}
    for offset, vintage in enumerate(
        pd.period_range("2004Q1", "2004Q3", freq="Q")
    ):
        values = base.copy()
        # Each later vintage revises history slightly and adds observations.
        values *= 1.0 + 0.001 * offset
        values[observations > vintage] = np.nan
        columns[vintage] = values
    return pd.DataFrame(columns, index=observations)


def _path(vintages: pd.DataFrame) -> pd.DataFrame:
    return recursive_selection_path(
        vintages, horizon=HORIZON, min_train_observations=MIN_TRAIN
    )


@pytest.fixture(scope="module")
def full_path() -> pd.DataFrame:
    """The three-vintage path, computed once because recursion is expensive."""

    return _path(_synthetic_vintages())


@pytest.fixture(scope="module")
def origin_panel() -> pd.DataFrame:
    """Origin panel at the permissive training floor, computed once."""

    return vintage_origin_panel(
        _synthetic_vintages(), horizon=HORIZON, min_train_observations=MIN_TRAIN
    )


def _fake_panel() -> pd.DataFrame:
    """One vintage, five origins, unit increments and known history lengths."""

    return pd.DataFrame(
        {
            "vintage": ["v0"] * 5,
            "origin_year": [1990, 1991, 1992, 1993, 1994],
            "target_year": [2000, 2001, 2002, 2003, 2004],
            "log_bayes_increment": [-10.0, -10.0, 1.0, 2.0, 3.0],
            "n_history_observations": [30, 31, 32, 33, 34],
        }
    )


def _fake_path(flags: list[bool]) -> pd.DataFrame:
    """A selection path whose log Bayes factors realise the given flags at zero."""

    return pd.DataFrame(
        {
            "vintage": [f"v{i}" for i in range(len(flags))],
            "log_bf_recursive": [1.0 if flag else -1.0 for flag in flags],
        }
    )


# --- recursion discipline -------------------------------------------------


def test_selection_at_vintage_unchanged_when_later_vintages_removed(full_path):
    truncated = _path(_synthetic_vintages().iloc[:, :2])

    assert len(truncated) == 2
    pd.testing.assert_frame_equal(full_path.iloc[:2].reset_index(drop=True), truncated)


def test_vintage_never_scores_a_target_after_its_publication_year(full_path):
    published = full_path["vintage"].str.slice(0, 4).astype(int)
    assert (full_path["last_target_year"] <= published).all()
    assert (full_path["latest_complete_year"] <= published).all()


def test_recursive_increments_ignore_later_observations_within_a_vintage():
    years = np.arange(1960, 2001)
    steps = years - 1960
    series = pd.Series(
        100.0 + 0.5 * steps + 0.01 * steps**2 + np.cos(steps / 3.0), index=years
    )
    perturbed = series.copy()
    perturbed.iloc[-1] *= 1.5

    base = compare_recursive_performance(
        series, horizon=HORIZON, min_train_observations=MIN_TRAIN
    ).scores.set_index("target_year")
    shifted = compare_recursive_performance(
        perturbed, horizon=HORIZON, min_train_observations=MIN_TRAIN
    ).scores.set_index("target_year")

    untouched = base.index[base.index < years[-1]]
    assert len(untouched) > 5
    pd.testing.assert_frame_equal(base.loc[untouched], shifted.loc[untouched])


def test_leakage_column_is_the_vintage_fitted_minus_recursive_gap(full_path):
    expected = (
        full_path["log_bf_vintage_fitted_matched"] - full_path["log_bf_recursive"]
    )
    np.testing.assert_allclose(full_path["leakage_log_bf"], expected)


# --- origin panel, windowing and the training floor -----------------------


def test_panel_expanding_sum_reproduces_the_direct_recursive_path(
    origin_panel, full_path
):
    derived = path_from_panel(origin_panel, min_train_observations=MIN_TRAIN)
    merged = full_path.merge(derived, on="vintage", suffixes=("_direct", "_panel"))
    assert len(merged) == len(full_path)
    np.testing.assert_allclose(
        merged["log_bf_recursive_direct"], merged["log_bf_recursive_panel"]
    )
    assert (merged["n_origins_direct"] == merged["n_origins_panel"]).all()


def test_raising_the_training_floor_only_drops_early_origins(origin_panel):
    """The claim the whole one-pass design rests on: increments are unchanged."""

    strict = vintage_origin_panel(
        _synthetic_vintages(), horizon=HORIZON, min_train_observations=MIN_TRAIN + 6
    )
    filtered = origin_panel[
        origin_panel["n_history_observations"] >= MIN_TRAIN + 6
    ].reset_index(drop=True)

    assert len(strict) < len(origin_panel)
    pd.testing.assert_frame_equal(filtered, strict.reset_index(drop=True))


def test_window_keeps_only_the_most_recent_origins():
    windowed = path_from_panel(_fake_panel(), min_train_observations=30, window=3)
    assert windowed.loc[0, "n_origins"] == 3
    assert windowed.loc[0, "first_origin_year"] == 1992
    assert windowed.loc[0, "log_bf_recursive"] == pytest.approx(6.0)


def test_window_at_least_as_long_as_the_path_equals_expanding():
    panel = _fake_panel()
    expanding = path_from_panel(panel, min_train_observations=30)
    for window in (5, 50):
        wide = path_from_panel(panel, min_train_observations=30, window=window)
        pd.testing.assert_frame_equal(expanding, wide)


def test_training_floor_filters_the_panel_before_the_window_applies():
    # Floor 32 drops the two -10 origins, leaving +1, +2, +3.
    path = path_from_panel(_fake_panel(), min_train_observations=32)
    assert path.loc[0, "n_origins"] == 3
    assert path.loc[0, "log_bf_recursive"] == pytest.approx(6.0)
    assert path.loc[0, "first_origin_year"] == 1992


def test_window_must_be_positive():
    with pytest.raises(ValueError):
        path_from_panel(_fake_panel(), min_train_observations=30, window=0)


# --- selection algebra ----------------------------------------------------


def test_durable_vintage_is_the_first_never_overturned():
    assert durable_selection_vintage(_fake_path([True, False, True, True])) == "v2"
    assert durable_selection_vintage(_fake_path([True, True, True])) == "v0"
    assert durable_selection_vintage(_fake_path([True, True, False])) is None


def test_runs_partition_the_path_and_alternate():
    runs = selection_runs(_fake_path([True, True, False, True, True, True]))
    assert runs["n_vintages"].sum() == 6
    assert list(runs["selected_model"]) == ["additive", "geometric", "additive"]
    assert list(runs["n_vintages"]) == [2, 1, 3]
    assert int(runs["is_reversal"].sum()) == len(runs) - 1


def test_single_run_has_no_reversal():
    runs = selection_runs(_fake_path([True, True, True]))
    assert len(runs) == 1
    assert not runs["is_reversal"].any()


def test_raising_the_threshold_weakly_delays_the_durable_vintage():
    path = pd.DataFrame(
        {
            "vintage": [f"v{i}" for i in range(6)],
            "log_bf_recursive": [-5.0, 1.0, 3.0, 2.0, 8.0, 9.0],
        }
    )
    sensitivity = threshold_sensitivity(path, (-10.0, 0.0, 2.5, 100.0))
    durable = list(sensitivity["durable_additive_vintage"])
    assert durable == ["v0", "v1", "v4", None]
    assert list(sensitivity["n_vintages_additive"]) == [6, 5, 3, 0]
    assert sensitivity["share_vintages_additive"].is_monotonic_decreasing


def test_threshold_shifts_the_selection_indicator():
    path = _fake_path([True, False, True])
    assert list(selected_additive(path, threshold=0.0)) == [True, False, True]
    assert not selected_additive(path, threshold=5.0).any()
    assert selected_additive(path, threshold=-5.0).all()


def test_empty_path_is_rejected():
    empty = pd.DataFrame({"vintage": [], "log_bf_recursive": []})
    with pytest.raises(ValueError):
        selection_runs(empty)
    with pytest.raises(ValueError):
        durable_selection_vintage(empty)
