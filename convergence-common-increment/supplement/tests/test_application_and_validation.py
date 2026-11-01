"""Focused tests for the application and held-out validation scripts (October 31 successor)."""

from __future__ import annotations

import importlib.util
from pathlib import Path

import numpy as np
import pandas as pd

PREP = Path(__file__).resolve().parents[1] / "papers/convergence_denominator/pipeline_2026-10-31"


def _load(name: str):
    spec = importlib.util.spec_from_file_location(name, PREP / f"{name}.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def test_published_slopes_reproduce_from_chart_data() -> None:
    app = _load("build_pwt_blog_application")
    raw = pd.read_csv(PREP / "pwt_blog_application/tpi_pwt_ga_chart_data.csv")
    panels = {t: raw[raw.trace.eq(t)].set_index("code").sort_index() for t in app.PANELS}
    assert len(panels[0]) == 103
    slopes = {t: app.slope_log2(panels[t].y.to_numpy(), panels[t].x.to_numpy())[0] for t in app.PANELS}
    assert np.allclose([slopes[0], slopes[2], slopes[4], slopes[6]], [-0.0021, 0.0026, -0.0007, -0.0040], atol=5e-5)
    assert abs(slopes[2] + slopes[4] + slopes[6] - slopes[0]) < 5e-5


def test_application_decomposition_identity() -> None:
    app = _load("build_pwt_blog_application")
    raw = pd.read_csv(PREP / "pwt_blog_application/tpi_pwt_ga_chart_data.csv")
    base = raw[raw.trace.eq(0)].set_index("code").sort_index()
    out = app.decomposition(base)
    assert out["countries"] == 103
    assert abs(out["conventional_slope_per_doubling"] - out["denominator_slope_per_doubling"] - out["residual_slope_per_doubling"]) < 1e-12
    assert out["denominator_slope_per_doubling"] < 0 < out["residual_slope_per_doubling"]


def test_loo_predictions_never_see_the_held_out_country() -> None:
    val = _load("build_benchmark_validation")
    rng = np.random.default_rng(5)
    frame = pd.DataFrame({"country": [f"C{i:02d}" for i in range(25)], "initial_level": np.linspace(0.3, 1.5, 25)})
    frame["final_level"] = frame.initial_level + 0.2 + rng.normal(0, 0.05, 25)
    res = val.evaluate(frame, years=20)
    assert res["countries"] == 25 and res["loo_failed_A"] == 0
    # Perturbing one held-out country's growth must not change the predictions for the others:
    # recompute LOO errors for the first country with the last country's final level altered.
    altered = frame.copy(); altered.loc[24, "final_level"] *= 1.5
    full = frame.rename(columns={"initial_level": "A0", "final_level": "AT"}); full["g"] = np.log(full.AT / full.A0) / 20
    alt = altered.rename(columns={"initial_level": "A0", "final_level": "AT"}); alt["g"] = np.log(alt.AT / alt.A0) / 20
    pred_full = val.fit_predict(full.drop(index=24), full.iloc[[24]], 20)
    pred_alt = val.fit_predict(alt.drop(index=24), alt.iloc[[24]], 20)
    for key in ["P", "A", "M", "L"]:
        assert np.allclose(pred_full[key], pred_alt[key])
