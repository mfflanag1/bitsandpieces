#!/usr/bin/env python3
"""Synthetic regression check: a held-out original never trains its own route."""

from __future__ import annotations

import importlib.util
from pathlib import Path

import numpy as np
import pandas as pd


source = Path(__file__).resolve().parent / "63_metr_accepted_output_routing.py"
spec = importlib.util.spec_from_file_location("accepted_output_routing", source)
assert spec is not None and spec.loader is not None
analysis = importlib.util.module_from_spec(spec)
spec.loader.exec_module(analysis)

# Each run uniquely determines the *opposite* route when it is held out.
# A draw that leaks its own outcome into training would vary across bootstraps.
sample = pd.DataFrame(
    {
        "alias": ["synthetic", "synthetic"],
        "task_id": ["one_task", "one_task"],
        "score_binarized": [1, 0],
        "generation_cost": [2.0, 2.0],
        "human_cost": [10.0, 10.0],
    }
)
original_bootstraps = analysis.BOOTSTRAPS
try:
    analysis.BOOTSTRAPS = 128
    draws, summary = analysis.bootstrap_repeated_policy(sample)
finally:
    analysis.BOOTSTRAPS = original_bootstraps

# Success held out: other run failed, so route human for 10.
# Failure held out: other run succeeded, so try AI and then human for 12.
# Mean cost 11 / mean human cost 10 = 1.1 in every resample.
if not np.allclose(draws["repeated_task_plugin"], 1.1, atol=1e-12):
    raise AssertionError("held-out original run leaked into validation evidence")
if not np.allclose(draws["repeated_task_lcb90"], 1.0, atol=1e-12):
    raise AssertionError("LCB route changed on fixed one-run training evidence")
if len(summary) != 2:
    raise AssertionError("unexpected synthetic bootstrap summary shape")

# Exercise a genuinely resampled (two-run) training pool too. For the unique
# success, every allowed prior run failed, so *all* plug-in probabilities must
# be zero regardless of random draws. A leaked copy of that success breaks it.
sample_three = pd.concat(
    (sample, sample.iloc[[1]].assign(generation_cost=3.0)),
    ignore_index=True,
)
seen_probabilities = []
original_route = analysis.optimal_route


def recording_route(success_probability, *args, **kwargs):
    seen_probabilities.append(np.asarray(success_probability).copy())
    return original_route(success_probability, *args, **kwargs)


try:
    analysis.BOOTSTRAPS = 128
    analysis.optimal_route = recording_route
    analysis.bootstrap_repeated_policy(sample_three)
finally:
    analysis.BOOTSTRAPS = original_bootstraps
    analysis.optimal_route = original_route

if len(seen_probabilities) != 6:
    raise AssertionError("unexpected number of three-run route calls")
if not np.allclose(seen_probabilities[0], 0):
    raise AssertionError("unique held-out success entered its own training pool")
if not np.any(seen_probabilities[2] > 0):
    raise AssertionError("three-run test did not exercise prior resampling")
print("Held-out original never trains its own route: PASS")
