"""Tests for the EU KLEMS convergence-replication panel construction."""

import sys
from pathlib import Path

import pandas as pd
import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from src.convergence_denominator import bridge_pwt_levels
from src.klems_convergence import GEO_TO_ISO3, build_anchored_panel, load_klems_tfp


def _synthetic_klems() -> pd.DataFrame:
    rows = []
    for country, growth in [("AUT", 1.02), ("DEU", 1.01), ("USA", 1.03)]:
        idx = 100.0
        for year in range(2000, 2006):
            rows.append({"sector": "TOT", "country": country, "year": year, "tfp": idx})
            idx *= growth
    return pd.DataFrame(rows)


def _synthetic_pwt() -> pd.DataFrame:
    return pd.DataFrame(
        {
            "country": ["AUT", "DEU", "USA", "JPN"],
            "year": [2000] * 4,
            "tfp_cross": [0.8, 0.9, 1.0, 0.7],
            "tfp_welfare_cross": [0.75, 0.85, 1.0, 0.65],
        }
    )


def test_geo_map_excludes_aggregates_and_is_iso3():
    assert not {"EU11", "EU12", "EU27", "EU27_2020"} & set(GEO_TO_ISO3)
    assert all(len(code) == 3 for code in GEO_TO_ISO3.values())
    assert len(set(GEO_TO_ISO3.values())) == len(GEO_TO_ISO3)


def test_build_anchored_panel_inner_joins_and_repeats_anchor():
    panel = build_anchored_panel(_synthetic_klems(), _synthetic_pwt(), "TOT", 2000)
    # JPN has no KLEMS path and must not appear; all KLEMS countries anchored.
    assert set(panel["country"]) == {"AUT", "DEU", "USA"}
    anchors = panel.groupby("country")["tfp_cross"].nunique()
    assert (anchors == 1).all()
    assert panel.loc[panel["country"].eq("AUT"), "tfp_cross"].iloc[0] == 0.8


def test_welfare_anchor_column_is_renamed():
    panel = build_anchored_panel(
        _synthetic_klems(), _synthetic_pwt(), "TOT", 2000,
        anchor_column="tfp_welfare_cross",
    )
    assert "tfp_cross" in panel.columns
    assert panel.loc[panel["country"].eq("AUT"), "tfp_cross"].iloc[0] == 0.75


def test_bridged_level_equals_anchor_times_index_ratio():
    panel = build_anchored_panel(_synthetic_klems(), _synthetic_pwt(), "TOT", 2000)
    bridged = bridge_pwt_levels(panel, 2000)
    aut = bridged[bridged["country"].eq("AUT")].sort_values("year")
    # level_t = anchor * index_t / index_start; growth 2% per year from 0.8.
    assert aut["level"].iloc[0] == pytest.approx(0.8)
    assert aut["level"].iloc[5] == pytest.approx(0.8 * 1.02**5)


def test_loader_cache_roundtrip(tmp_path):
    source = tmp_path / "growth_accounts.csv"
    frame = pd.DataFrame(
        {
            "nace_r2_code": ["TOT", "TOT", "MARKT", "A", "TOT"],
            "geo_code": ["AT", "AT", "AT", "AT", "EU27"],
            "year": [2000, 2001, 2000, 2000, 2000],
            "var": ["VATFP_I", "VATFP_I", "VATFP_I", "VATFP_I", "VATFP_I"],
            "value": [100.0, 102.0, 99.0, 98.0, 100.0],
        }
    )
    frame.to_csv(source, index=False)
    cache = tmp_path / "cache.csv"
    loaded = load_klems_tfp(filepath=source, cache=cache)
    # Sector detail (A) and aggregate geographies (EU27) are excluded.
    assert set(loaded["sector"]) == {"TOT", "MARKT"}
    assert set(loaded["country"]) == {"AUT"}
    assert cache.exists()
    again = load_klems_tfp(filepath=source, cache=cache)
    pd.testing.assert_frame_equal(loaded, again)
