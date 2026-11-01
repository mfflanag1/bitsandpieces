"""Regression locks for the independent convergence-denominator replication."""

from pathlib import Path

import numpy as np
import pandas as pd
import pytest


ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "output" / "convergence_denominator_replication"


def test_replication_windows_preserve_exact_decomposition_and_sign_rule():
    windows = pd.read_csv(RESULTS / "replication_windows.csv")
    assert len(windows) == 7
    assert (windows["mean_absolute_increment"] > 0).all()
    assert (windows["denominator_beta"] < 0).all()
    assert np.allclose(
        windows["actual_beta"],
        windows["denominator_beta"] + windows["residual_beta"],
    )


def test_oecd_worker_replication_is_large_but_not_called_tfp():
    windows = pd.read_csv(RESULTS / "replication_windows.csv")
    row = windows[
        windows["dataset"].eq("OECD GDP per person employed")
        & windows["start_year"].eq(1999)
    ].iloc[0]
    assert row["countries"] == 41
    assert row["denominator_share_of_negative_beta"] == pytest.approx(
        0.9521764172452484
    )
    assert row["residual_beta"] == pytest.approx(-0.0010105334405248)


def test_maddison_replication_has_residual_divergence_in_every_window():
    windows = pd.read_csv(RESULTS / "replication_windows.csv")
    maddison = windows[windows["dataset"].eq("Maddison GDP per capita")]
    assert len(maddison) == 3
    assert (maddison["residual_beta"] > 0).all()

    bootstrap = pd.read_csv(RESULTS / "bootstrap_summary.csv")
    maddison_bootstrap = bootstrap[
        bootstrap["dataset"].eq("Maddison GDP per capita")
    ]
    assert (maddison_bootstrap["prob_residual_beta_nonnegative"] == 1).all()
