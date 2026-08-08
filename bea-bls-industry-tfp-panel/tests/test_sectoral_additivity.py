"""Tests for sectoral KLEMS aggregation and model comparison."""

import numpy as np
import pandas as pd
import pytest

from src.sectoral_additivity import (
    SectoralKlems,
    aggregate_exposure_to_production_account,
    aggregate_log_growth,
    chain_log_growth,
    common_index_base_years,
    domar_weights,
)


def _panel() -> SectoralKlems:
    years = [2000, 2001, 2002]
    industries = ["A", "B"]
    tfp = pd.DataFrame(
        [[100.0, 110.0, 121.0], [100.0, 100.0, 100.0]],
        index=industries,
        columns=years,
    )
    gross_output = pd.DataFrame(
        [[60.0, 60.0, 60.0], [40.0, 40.0, 40.0]],
        index=industries,
        columns=years,
    )
    value_added = pd.DataFrame(
        [[30.0, 30.0, 30.0], [20.0, 20.0, 20.0]],
        index=industries,
        columns=years,
    )
    return SectoralKlems(tfp, gross_output, value_added)


def test_domar_weights_use_aggregate_value_added_denominator():
    weights = domar_weights(_panel())
    assert weights.loc["A", 2000] == pytest.approx(1.2)
    assert weights.loc["B", 2000] == pytest.approx(0.8)


def test_aggregate_growth_is_sum_of_industry_contributions():
    aggregate, contributions = aggregate_log_growth(_panel())
    assert aggregate.loc[2001] == pytest.approx(1.2 * np.log(1.1))
    assert aggregate.loc[2001] == pytest.approx(contributions[2001].sum())


def test_fixed_and_observed_weights_match_when_weights_are_constant():
    observed, _ = aggregate_log_growth(_panel())
    fixed, _ = aggregate_log_growth(_panel(), fixed_weight_year=2000)
    assert np.allclose(observed.iloc[1:], fixed.iloc[1:])


def test_chain_log_growth_recovers_compounded_index():
    growth = pd.Series([np.nan, np.log(1.1), np.log(1.1)], index=[2000, 2001, 2002])
    result = chain_log_growth(growth)
    assert result.tolist() == pytest.approx([100.0, 110.0, 121.0])


def test_fixed_weight_year_must_exist():
    with pytest.raises(ValueError, match="fixed_weight_year"):
        aggregate_log_growth(_panel(), fixed_weight_year=1999)


def test_exposure_concordance_uses_employment_weights_and_composites():
    exposure = pd.DataFrame(
        {
            "naics": ["311", "312", "541"],
            "dv_rating_beta": [0.2, 0.6, 0.9],
            "published_detailed_employment": [75.0, 25.0, 50.0],
        }
    )
    mapping = pd.DataFrame(
        {
            "industry": ["Food and tobacco", "Professional services"],
            "production_code": ["311FT", "5412OP"],
            "naics_definition": ["311, 312", "5412-5414, 5416-5419"],
        }
    )
    result = aggregate_exposure_to_production_account(exposure, mapping)
    values = result.set_index("industry")["dv_rating_beta"]
    assert values["Food and tobacco"] == pytest.approx(0.3)
    assert values["Professional services"] == pytest.approx(0.9)


def test_common_index_base_years_flags_separately_normalized_panel():
    panel = pd.DataFrame(
        {
            2016: [90.0, 110.0, 80.0],
            2017: [100.0, 100.0, 100.0],
            2018: [105.0, 98.0, 120.0],
        }
    )
    assert common_index_base_years(panel) == [2017]
