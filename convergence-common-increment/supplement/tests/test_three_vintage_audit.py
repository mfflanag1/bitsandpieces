"""Focused tests for the corrected PWT release comparison."""

from __future__ import annotations

import importlib.util
from pathlib import Path

import numpy as np
import pandas as pd
import pytest


SCRIPT = (Path(__file__).resolve().parents[1] / "papers/convergence_denominator"
          / "pipeline_2026-10-17/build_three_vintage_audit.py")
SPEC = importlib.util.spec_from_file_location("three_vintage_audit", SCRIPT)
assert SPEC is not None and SPEC.loader is not None
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


def test_hash_gate_rejects_mislabeled_workbook(tmp_path: Path) -> None:
    path = tmp_path / "pwt100.xlsx"
    path.write_bytes(b"not official PWT 10.0")
    with pytest.raises(ValueError, match="PWT 10.0"):
        MODULE.checked(path, "10.0")


def test_paired_bootstrap_is_exact_zero_for_identical_vintages() -> None:
    base = pd.DataFrame({"country": [f"C{i:02d}" for i in range(60)],
                         "initial_level": np.linspace(.4, 1.4, 60)})
    base["final_level"] = base.initial_level + .2
    endpoints = {version: base.copy() for version in ["10.0", "10.01", "11.0"]}
    result = MODULE.paired_differences(endpoints, draws=99)
    assert len(result) == 3
    assert (result[["p025", "median", "p975"]].abs() < 1e-12).all().all()
    assert (result.prob_ge_zero == 1).all()
