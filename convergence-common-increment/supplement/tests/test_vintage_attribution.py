"""Focused tests for the matched-release attribution script (October 31 successor)."""

from __future__ import annotations

import importlib.util
from pathlib import Path

import numpy as np
import pandas as pd
import pytest


SCRIPT = (Path(__file__).resolve().parents[1] / "papers/convergence_denominator"
          / "pipeline_2026-10-31/build_vintage_attribution.py")
SPEC = importlib.util.spec_from_file_location("vintage_attribution", SCRIPT)
assert SPEC is not None and SPEC.loader is not None
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


def _panel(anchor: np.ndarray, growth: np.ndarray, start: int = 1999, end: int = 2019) -> pd.DataFrame:
    countries = [f"C{i:02d}" for i in range(len(anchor))]
    rows = []
    for c, a, g in zip(countries, anchor, growth):
        rows.append({"country": c, "year": start, "tfp": 1.0, "tfp_cross": a})
        rows.append({"country": c, "year": end, "tfp": g, "tfp_cross": np.nan})
    return pd.DataFrame(rows)


def test_hash_gate_rejects_wrong_workbook(tmp_path: Path) -> None:
    path = tmp_path / "pwt1001.xlsx"
    path.write_bytes(b"not the official 10.01 workbook")
    with pytest.raises(ValueError, match="PWT 10.01"):
        MODULE.checked(path, "10.01")


def test_hybrid_endpoints_switch_exactly_one_channel() -> None:
    rng = np.random.default_rng(3)
    anchor_a = np.linspace(0.4, 1.4, 12)
    growth_a = 1 + rng.uniform(0.0, 0.5, 12)
    frames = {"A": _panel(anchor_a, growth_a), "B": _panel(anchor_a * 1.1, growth_a * 0.9)}
    countries = sorted(frames["A"].country.unique())
    anchor_switched = MODULE.hybrid_endpoints(frames, "B", "A", 1999, 2019, countries)
    growth_switched = MODULE.hybrid_endpoints(frames, "A", "B", 1999, 2019, countries)
    assert np.allclose(anchor_switched.initial_level, anchor_a * 1.1)
    assert np.allclose(anchor_switched.final_level / anchor_switched.initial_level, growth_a)
    assert np.allclose(growth_switched.initial_level, anchor_a)
    assert np.allclose(growth_switched.final_level / growth_switched.initial_level, growth_a * 0.9)


def test_country_weights_reproduce_residual_beta() -> None:
    rng = np.random.default_rng(11)
    endpoints = pd.DataFrame({"country": [f"C{i:02d}" for i in range(30)],
                              "initial_level": np.linspace(0.3, 1.2, 30)})
    endpoints["final_level"] = endpoints.initial_level * (1 + rng.uniform(0.1, 0.6, 30))
    sample, stats = MODULE.decompose(endpoints, years=20)
    assert abs(sample.w.sum()) < 1e-12
    assert abs((sample.w * sample.residual_log_growth).sum() - stats["residual_beta"]) < 1e-12
    assert abs((sample.w * sample.denominator_log_growth).sum() - stats["denominator_beta"]) < 1e-12
