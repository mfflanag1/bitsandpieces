"""Accounting identities for AI attempts and accepted-output costs."""

from __future__ import annotations

import numpy as np


def policy_costs(
    success_probability,
    attempt_cost,
    human_fallback_cost,
) -> dict[str, np.ndarray]:
    """Return oracle-routing, deploy/fallback, and retry costs.

    Retry costs are infinite when the success probability is zero.
    """
    p = np.asarray(success_probability, dtype=float)
    c = np.asarray(attempt_cost, dtype=float)
    h = np.asarray(human_fallback_cost, dtype=float)
    if np.any((p < 0) | (p > 1)):
        raise ValueError("success probability must lie in [0, 1]")
    if np.any(c < 0) or np.any(h < 0):
        raise ValueError("costs must be nonnegative")
    oracle = p * c + (1 - p) * h
    fallback = c + (1 - p) * h
    retry = np.divide(
        c,
        p,
        out=np.full(np.broadcast_shapes(c.shape, p.shape), np.inf),
        where=p > 0,
    )
    return {
        "oracle": oracle,
        "fallback": fallback,
        "retry": retry,
    }


def accepted_output_saving(
    success,
    attempt_cost,
    human_fallback_cost,
    verification_cost=0,
    failed_work_salvage: float = 0,
) -> np.ndarray:
    """Return saving relative to direct human production of one accepted output.

    An attempted AI output is verified, successful outputs are accepted, and
    unsuccessful outputs are completed by a human. ``failed_work_salvage`` is
    the share of baseline human cost avoided even after an unsuccessful run.
    """
    y = np.asarray(success, dtype=float)
    c = np.asarray(attempt_cost, dtype=float)
    h = np.asarray(human_fallback_cost, dtype=float)
    v = np.asarray(verification_cost, dtype=float)
    if np.any((y < 0) | (y > 1)):
        raise ValueError("success must lie in [0, 1]")
    if np.any(c < 0) or np.any(h < 0) or np.any(v < 0):
        raise ValueError("costs must be nonnegative")
    if not 0 <= failed_work_salvage <= 1:
        raise ValueError("failed-work salvage must lie in [0, 1]")
    accepted_human_equivalent = (
        y + (1 - y) * failed_work_salvage
    ) * h
    return accepted_human_equivalent - c - v


def optimal_route(
    success_probability,
    expected_attempt_cost,
    human_fallback_cost,
    verification_cost=0,
    failed_work_salvage: float = 0,
) -> np.ndarray:
    """Choose AI-first production when expected accepted-output saving is nonnegative."""
    expected_saving = accepted_output_saving(
        success_probability,
        expected_attempt_cost,
        human_fallback_cost,
        verification_cost=verification_cost,
        failed_work_salvage=failed_work_salvage,
    )
    return expected_saving >= 0


def normalized_weighted_mean(values, weights) -> float:
    """Return a finite weighted mean."""
    value_array = np.asarray(values, dtype=float)
    weight_array = np.asarray(weights, dtype=float)
    valid = np.isfinite(value_array) & np.isfinite(weight_array)
    if not valid.any() or weight_array[valid].sum() <= 0:
        raise ValueError("no positive-weight finite observations")
    return float(np.average(value_array[valid], weights=weight_array[valid]))


def fallback_frontier(
    success_probability,
    attempt_cost,
    human_fallback_cost,
    human_minutes,
) -> dict[str, np.ndarray]:
    """Return verification budgets and required failed-work salvage rates."""
    p = np.asarray(success_probability, dtype=float)
    c = np.asarray(attempt_cost, dtype=float)
    h = np.asarray(human_fallback_cost, dtype=float)
    minutes = np.asarray(human_minutes, dtype=float)
    if np.any((p < 0) | (p > 1)):
        raise ValueError("success probability must lie in [0, 1]")
    if np.any(c < 0) or np.any(h <= 0) or np.any(minutes <= 0):
        raise ValueError("costs and human minutes must be positive")

    verification_budget = p * h - c
    normalized_budget = verification_budget / h
    minute_budget = verification_budget / (h / minutes)
    required_salvage = np.zeros(np.broadcast_shapes(p.shape, c.shape, h.shape))
    unsuccessful = p < 1
    required_salvage[unsuccessful] = np.maximum(
        0,
        (c[unsuccessful] / h[unsuccessful] - p[unsuccessful])
        / (1 - p[unsuccessful]),
    )
    required_salvage[~unsuccessful] = np.where(
        c[~unsuccessful] < h[~unsuccessful], 0.0, np.inf
    )
    return {
        "verification_budget": verification_budget,
        "normalized_verification_budget": normalized_budget,
        "verification_budget_minutes": minute_budget,
        "required_salvage": required_salvage,
    }


def token_price_frontier(
    success_probability,
    human_fallback_cost,
    tokens_per_attempt,
    weights,
    verification_share: float = 0,
) -> float:
    """Return the aggregate break-even dollars per million recorded tokens."""
    p = np.asarray(success_probability, dtype=float)
    h = np.asarray(human_fallback_cost, dtype=float)
    tokens = np.asarray(tokens_per_attempt, dtype=float)
    w = np.asarray(weights, dtype=float)
    if np.any((p < 0) | (p > 1)):
        raise ValueError("success probability must lie in [0, 1]")
    if np.any(h <= 0) or np.any(tokens <= 0) or np.any(w < 0):
        raise ValueError("human cost, tokens, and aggregate weight must be valid")
    if verification_share < 0:
        raise ValueError("verification share must be nonnegative")
    denominator = np.sum(w * tokens)
    if denominator <= 0:
        raise ValueError("weighted tokens must be positive")
    return float(
        1_000_000
        * np.sum(w * (p - verification_share) * h)
        / denominator
    )


def fallback_wage_frontier(
    success_probability,
    attempt_cost,
    human_minutes_lower_bound,
    verification_share: float = 0,
) -> float:
    """Return the conservative break-even developer wage in dollars/hour.

    Human minutes may be lower bounds. In that case the returned threshold is
    an upper bound on the threshold obtained from the unknown actual minutes.
    A nonpositive accepted-minute denominator has no finite frontier.
    """
    p = np.asarray(success_probability, dtype=float)
    c = np.asarray(attempt_cost, dtype=float)
    minutes = np.asarray(human_minutes_lower_bound, dtype=float)
    if np.any((p < 0) | (p > 1)):
        raise ValueError("success probability must lie in [0, 1]")
    if np.any(c < 0) or np.any(minutes < 0):
        raise ValueError("cost and human minutes must be nonnegative")
    if verification_share < 0:
        raise ValueError("verification share must be nonnegative")
    denominator = np.sum((p - verification_share) * minutes)
    if denominator <= 0:
        return float("inf")
    return float(60 * np.sum(c) / denominator)
