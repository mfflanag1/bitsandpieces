"""State-space comparison of conditionally additive and geometric TFP growth.

This module implements the unconstrained maximum-likelihood benchmark in Jones,
López-Salido, and Philippon (2026), *Is Growth Additive?*.  It is deliberately
separate from :mod:`src.models`, whose fixed-trend forecast comparison is retained
for replication of the original project.

The state is ``(transformed TFP level, latent drift)``.  For the additive model
the transformation is the identity; for the geometric model it is the natural
logarithm.  Parameters govern observation/level noise and drift innovations.

Scale fix (results-repo copy, 26 Nov 2026).  The original module initialised the
Kalman filter with covariance ``diag(1e-8, 0.25**2)`` in absolute units and
bounded the log innovation standard deviations in absolute units.  For the
geometric model (log levels) that is scale-free, but for the additive model
(levels) a drift prior sd of 0.25 is diffuse when the level is near 1 and
informative when the level is near 100, so the additive-vs-geometric log Bayes
factor changed when a series was multiplied by a constant.  With
``prior="relative"`` (now the default) the additive model is fitted on the series
divided by its first finite level, which is part of every training history, and
the fitted parameters, states and covariances are mapped back to the original
units.  This is the same as scaling the initial covariance, the bounds and the
starting values with that level, and it makes the log Bayes factor invariant
to rescaling the data (exactly in exact arithmetic; in practice up to the
optimiser's tolerance, about 1e-4 log points in the tests).  ``prior="absolute"`` reproduces the original
module bit for bit.  ``drift_prior_sd`` sets the initial drift sd (0.25 in the
original); for the additive model under ``prior="relative"`` it is measured in
units of the first level, for the geometric model in log points.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

import numpy as np
import pandas as pd
from scipy.optimize import minimize
from scipy.stats import norm


GrowthModel = Literal["additive", "geometric"]
PriorMode = Literal["relative", "absolute"]
DRIFT_PRIOR_SD = 0.25


@dataclass(frozen=True)
class StateSpaceFit:
    """Maximum-likelihood fit and causal filtered states."""

    model: GrowthModel
    sigma_level: float
    sigma_trend: float
    log_likelihood: float
    years: np.ndarray
    observed: np.ndarray
    filtered_state: np.ndarray
    filtered_covariance: np.ndarray
    converged: bool


@dataclass(frozen=True)
class ForecastComparison:
    """Prequential forecast comparison at one horizon."""

    horizon: int
    scores: pd.DataFrame
    cumulative_log_bayes_factor: float
    additive_rmse: float
    geometric_rmse: float
    posterior_weight_additive: float


def prepare_annual_series(
    series: pd.Series,
    *,
    omit_years: tuple[int, ...] = (),
    normalize: bool = True,
) -> pd.Series:
    """Return a complete annual index with explicitly missing omitted years."""

    clean = pd.Series(series, dtype=float).copy()
    clean.index = clean.index.astype(int)
    clean = clean.groupby(level=0).last().sort_index()
    clean = clean.replace([np.inf, -np.inf], np.nan)
    if clean.dropna().empty:
        raise ValueError("TFP series contains no finite observations")
    if (clean.dropna() <= 0).any():
        raise ValueError("TFP levels must be strictly positive")

    years = np.arange(int(clean.index.min()), int(clean.index.max()) + 1)
    clean = clean.reindex(years)
    if omit_years:
        clean.loc[clean.index.isin(omit_years)] = np.nan
    if normalize:
        first = clean.dropna().iloc[0]
        clean = clean / first
    clean.name = series.name or "tfp"
    return clean


def _transform(values: np.ndarray, model: GrowthModel) -> np.ndarray:
    if model == "additive":
        return values.copy()
    if model == "geometric":
        if np.any(values[np.isfinite(values)] <= 0):
            raise ValueError("Geometric model requires positive TFP levels")
        return np.log(values)
    raise ValueError(f"Unknown growth model: {model}")


def _system_covariance(sigma_level: float, sigma_trend: float) -> np.ndarray:
    # Paper's G matrix: the drift innovation enters both current level and trend.
    loading = np.array(
        [[sigma_level, sigma_trend], [0.0, sigma_trend]], dtype=float
    )
    return loading @ loading.T


def _kalman_filter(
    transformed: np.ndarray,
    sigma_level: float,
    sigma_trend: float,
    drift_prior_sd: float = DRIFT_PRIOR_SD,
) -> tuple[float, np.ndarray, np.ndarray]:
    """Filter a local linear trend and return Gaussian log likelihood."""

    if sigma_level <= 0 or sigma_trend <= 0:
        return -np.inf, np.empty((0, 2)), np.empty((0, 2, 2))

    n = len(transformed)
    transition = np.array([[1.0, 1.0], [0.0, 1.0]])
    process_cov = _system_covariance(sigma_level, sigma_trend)
    observation = np.array([1.0, 0.0])

    finite = np.flatnonzero(np.isfinite(transformed))
    if len(finite) < 8:
        raise ValueError("At least eight finite annual observations are required")
    first = int(finite[0])
    later = finite[finite > first]
    initial_drift = 0.0
    if len(later):
        gap = int(later[0] - first)
        initial_drift = (transformed[later[0]] - transformed[first]) / gap

    state = np.array([transformed[first], initial_drift], dtype=float)
    covariance = np.diag([1e-8, drift_prior_sd**2])
    filtered_state = np.full((n, 2), np.nan)
    filtered_cov = np.full((n, 2, 2), np.nan)
    log_likelihood = 0.0

    for t in range(n):
        if t < first:
            continue
        if t > first:
            state = transition @ state
            covariance = transition @ covariance @ transition.T + process_cov

        value = transformed[t]
        if np.isfinite(value):
            innovation = value - observation @ state
            innovation_var = float(observation @ covariance @ observation)
            if not np.isfinite(innovation_var) or innovation_var <= 1e-14:
                return -np.inf, filtered_state, filtered_cov
            log_likelihood += norm.logpdf(innovation, scale=np.sqrt(innovation_var))
            gain = covariance @ observation / innovation_var
            state = state + gain * innovation
            covariance = covariance - np.outer(gain, observation @ covariance)
            covariance = (covariance + covariance.T) / 2.0

        filtered_state[t] = state
        filtered_cov[t] = covariance

    return float(log_likelihood), filtered_state, filtered_cov


def fit_state_space(
    series: pd.Series,
    model: GrowthModel,
    *,
    maxiter: int = 2_000,
    prior: PriorMode = "relative",
    drift_prior_sd: float = DRIFT_PRIOR_SD,
) -> StateSpaceFit:
    """Estimate the model's two innovation standard deviations by MLE.

    See the module docstring for ``prior`` and ``drift_prior_sd``.
    """

    if prior not in ("relative", "absolute"):
        raise ValueError(f"Unknown prior mode: {prior}")
    annual = prepare_annual_series(series, normalize=False)
    observed = annual.to_numpy(dtype=float)
    transformed = _transform(observed, model)
    # Units in which the additive model is fitted: its first finite level.
    unit = 1.0
    if prior == "relative" and model == "additive":
        unit = float(transformed[np.isfinite(transformed)][0])
        transformed = transformed / unit
    finite_values = transformed[np.isfinite(transformed)]
    differences = np.diff(finite_values)
    scale = max(float(np.nanstd(differences)), 1e-3)

    def objective(log_sigmas: np.ndarray) -> float:
        sigma_level, sigma_trend = np.exp(log_sigmas)
        likelihood, _, _ = _kalman_filter(
            transformed,
            sigma_level=sigma_level,
            sigma_trend=sigma_trend,
            drift_prior_sd=drift_prior_sd,
        )
        return -likelihood if np.isfinite(likelihood) else 1e100

    starts = [
        np.log([max(scale * 0.8, 1e-4), max(scale * 0.08, 1e-5)]),
        np.log([max(scale, 1e-4), max(scale * 0.02, 1e-5)]),
        np.log([max(scale * 0.5, 1e-4), max(scale * 0.2, 1e-5)]),
    ]
    bounds = [(-13.8, 1.0), (-13.8, 0.0)]
    candidates = [
        minimize(
            objective,
            start,
            method="L-BFGS-B",
            bounds=bounds,
            options={"maxiter": maxiter},
        )
        for start in starts
    ]
    result = min(candidates, key=lambda candidate: candidate.fun)
    sigma_level, sigma_trend = np.exp(result.x)
    likelihood, states, covariances = _kalman_filter(
        transformed,
        sigma_level=sigma_level,
        sigma_trend=sigma_trend,
        drift_prior_sd=drift_prior_sd,
    )
    if unit != 1.0:
        # Back to the data's own units; the likelihood gains the Jacobian.
        sigma_level, sigma_trend = sigma_level * unit, sigma_trend * unit
        states = states * unit
        covariances = covariances * unit**2
        # Every finite observation, the first included, enters the likelihood.
        likelihood = likelihood - int(np.isfinite(transformed).sum()) * np.log(abs(unit))

    return StateSpaceFit(
        model=model,
        sigma_level=float(sigma_level),
        sigma_trend=float(sigma_trend),
        log_likelihood=likelihood,
        years=annual.index.to_numpy(dtype=int),
        observed=observed,
        filtered_state=states,
        filtered_covariance=covariances,
        converged=bool(result.success),
    )


def _forecast_transformed(
    fit: StateSpaceFit, origin_index: int, horizon: int
) -> tuple[float, float]:
    transition = np.array([[1.0, 1.0], [0.0, 1.0]])
    process_cov = _system_covariance(fit.sigma_level, fit.sigma_trend)
    state = fit.filtered_state[origin_index].copy()
    covariance = fit.filtered_covariance[origin_index].copy()
    if not np.isfinite(state).all() or not np.isfinite(covariance).all():
        raise ValueError("Forecast origin has no filtered state")
    for _ in range(horizon):
        state = transition @ state
        covariance = transition @ covariance @ transition.T + process_cov
    variance = float(covariance[0, 0])
    if variance <= 0 or not np.isfinite(variance):
        raise FloatingPointError("Non-positive forecast variance")
    return float(state[0]), variance


def _level_forecast_and_score(
    fit: StateSpaceFit,
    origin_index: int,
    horizon: int,
    realized_level: float,
) -> tuple[float, float]:
    mean, variance = _forecast_transformed(fit, origin_index, horizon)
    sd = np.sqrt(variance)
    if fit.model == "additive":
        point = mean
        log_score = norm.logpdf(realized_level, loc=mean, scale=sd)
    else:
        # Conditional median in levels, matching the paper's point forecast.
        point = float(np.exp(mean))
        log_score = norm.logpdf(
            np.log(realized_level), loc=mean, scale=sd
        ) - np.log(realized_level)
    return point, float(log_score)


def compare_predictive_performance(
    series: pd.Series,
    *,
    horizon: int = 10,
    prior_additive: float = 0.10,
    tempering: float = 0.25,
    prior: PriorMode = "relative",
    drift_prior_sd: float = DRIFT_PRIOR_SD,
) -> ForecastComparison:
    """Fit both models and compare causal h-step predictive performance."""

    if horizon < 1:
        raise ValueError("horizon must be positive")
    if not 0 < prior_additive < 1:
        raise ValueError("prior_additive must lie strictly between zero and one")

    annual = prepare_annual_series(series, normalize=False)
    options = {"prior": prior, "drift_prior_sd": drift_prior_sd}
    additive = fit_state_space(annual, "additive", **options)
    geometric = fit_state_space(annual, "geometric", **options)
    rows: list[dict[str, float | int]] = []

    for origin in range(len(annual) - horizon):
        target = origin + horizon
        realized = float(annual.iloc[target])
        if not np.isfinite(realized) or not np.isfinite(annual.iloc[origin]):
            continue
        add_point, add_score = _level_forecast_and_score(
            additive, origin, horizon, realized
        )
        geo_point, geo_score = _level_forecast_and_score(
            geometric, origin, horizon, realized
        )
        rows.append(
            {
                "origin_year": int(annual.index[origin]),
                "target_year": int(annual.index[target]),
                "realized": realized,
                "additive_forecast": add_point,
                "geometric_forecast": geo_point,
                "additive_log_score": add_score,
                "geometric_log_score": geo_score,
                "log_bayes_increment": add_score - geo_score,
            }
        )

    scores = pd.DataFrame(rows)
    if scores.empty:
        raise ValueError("No evaluable forecast origins for requested horizon")
    log_bayes_factor = float(scores["log_bayes_increment"].sum())
    add_rmse = float(
        np.sqrt(np.mean((scores["realized"] - scores["additive_forecast"]) ** 2))
    )
    geo_rmse = float(
        np.sqrt(np.mean((scores["realized"] - scores["geometric_forecast"]) ** 2))
    )
    prior_log_odds = np.log(prior_additive / (1.0 - prior_additive))
    posterior_log_odds = prior_log_odds + tempering * log_bayes_factor
    posterior_weight = float(1.0 / (1.0 + np.exp(-posterior_log_odds)))

    return ForecastComparison(
        horizon=horizon,
        scores=scores,
        cumulative_log_bayes_factor=log_bayes_factor,
        additive_rmse=add_rmse,
        geometric_rmse=geo_rmse,
        posterior_weight_additive=posterior_weight,
    )


def compare_recursive_performance(
    series: pd.Series,
    *,
    horizon: int = 10,
    min_train_observations: int = 30,
    prior_additive: float = 0.10,
    tempering: float = 0.25,
    prior: PriorMode = "relative",
    drift_prior_sd: float = DRIFT_PRIOR_SD,
) -> ForecastComparison:
    """Compare forecasts with parameters re-estimated at every origin.

    This is the strict no-look-ahead counterpart to
    :func:`compare_predictive_performance`.  It is intentionally slower: each
    forecast uses only observations available at its origin.
    """

    annual = prepare_annual_series(series, normalize=False)
    if horizon < 1:
        raise ValueError("horizon must be positive")
    options = {"prior": prior, "drift_prior_sd": drift_prior_sd}
    rows: list[dict[str, float | int]] = []

    for origin in range(len(annual) - horizon):
        target = origin + horizon
        history = annual.iloc[: origin + 1]
        realized = float(annual.iloc[target])
        if (
            history.notna().sum() < min_train_observations
            or not np.isfinite(history.iloc[-1])
            or not np.isfinite(realized)
        ):
            continue

        additive = fit_state_space(history, "additive", **options)
        geometric = fit_state_space(history, "geometric", **options)
        add_point, add_score = _level_forecast_and_score(
            additive, len(history) - 1, horizon, realized
        )
        geo_point, geo_score = _level_forecast_and_score(
            geometric, len(history) - 1, horizon, realized
        )
        rows.append(
            {
                "origin_year": int(history.index[-1]),
                "target_year": int(annual.index[target]),
                "realized": realized,
                "additive_forecast": add_point,
                "geometric_forecast": geo_point,
                "additive_log_score": add_score,
                "geometric_log_score": geo_score,
                "log_bayes_increment": add_score - geo_score,
                "additive_sigma_level": additive.sigma_level,
                "additive_sigma_trend": additive.sigma_trend,
                "geometric_sigma_level": geometric.sigma_level,
                "geometric_sigma_trend": geometric.sigma_trend,
            }
        )

    scores = pd.DataFrame(rows)
    if scores.empty:
        raise ValueError("No evaluable recursive forecast origins")
    log_bayes_factor = float(scores["log_bayes_increment"].sum())
    add_rmse = float(
        np.sqrt(np.mean((scores["realized"] - scores["additive_forecast"]) ** 2))
    )
    geo_rmse = float(
        np.sqrt(np.mean((scores["realized"] - scores["geometric_forecast"]) ** 2))
    )
    prior_log_odds = np.log(prior_additive / (1.0 - prior_additive))
    posterior_log_odds = prior_log_odds + tempering * log_bayes_factor
    posterior_weight = float(1.0 / (1.0 + np.exp(-posterior_log_odds)))
    return ForecastComparison(
        horizon=horizon,
        scores=scores,
        cumulative_log_bayes_factor=log_bayes_factor,
        additive_rmse=add_rmse,
        geometric_rmse=geo_rmse,
        posterior_weight_additive=posterior_weight,
    )
