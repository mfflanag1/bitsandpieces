"""Tests for real-time productivity vintage handling."""

import numpy as np
import pandas as pd

from src.real_time_productivity import annual_series_for_vintage, revision_diagnostics


def _vintages():
    observations = pd.period_range("1990Q1", "2020Q4", freq="Q")
    values = 100 + np.arange(len(observations), dtype=float)
    return pd.DataFrame(
        {
            pd.Period("2020Q1", freq="Q"): values,
            pd.Period("2020Q2", freq="Q"): values * 1.01,
        },
        index=observations,
    )


def test_annual_vintage_requires_four_quarters():
    data = _vintages()
    data.loc[pd.Period("2020Q4", freq="Q"), pd.Period("2020Q1", freq="Q")] = np.nan
    annual = annual_series_for_vintage(data, pd.Period("2020Q1", freq="Q"))
    assert annual.index.max() == 2019


def test_revision_diagnostic_uses_common_years():
    diagnostics = revision_diagnostics(_vintages())
    assert len(diagnostics) == 1
    assert diagnostics.loc[0, "common_years"] == 31
    assert diagnostics.loc[0, "revision_rms_log_points"] == pytest.approx(np.log(1.01))


import pytest  # placed last to keep the numerical fixtures prominent
