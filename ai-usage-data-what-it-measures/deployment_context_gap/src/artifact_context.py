"""Artifact-composition diagnostics for the AEI deployment-context gap.

The estimands are descriptive. Platform and artifact choice are not assigned,
and the public release contains task-level marginals rather than interaction
level joint observations.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

import numpy as np
import pandas as pd
import statsmodels.api as sm
from scipy.optimize import linprog

from .deployment_capital import (
    _normalize_task_id,
    build_external_task_id_weights,
    overlap_sample,
)


STRUCTURED_ARTIFACTS = {
    "artifact_app_or_website_pct",
    "artifact_chart_or_visualization_pct",
    "artifact_code_fix_or_debug_pct",
    "artifact_config_or_infra_pct",
    "artifact_data_or_spreadsheet_pct",
    "artifact_game_or_interactive_pct",
    "artifact_ml_or_ai_system_pct",
    "artifact_script_or_snippet_pct",
    "artifact_sql_or_database_query_pct",
    "artifact_ui_or_design_mockup_pct",
}


@dataclass(frozen=True)
class ArtifactAdjustedResult:
    variance_target: float
    n_components: int
    explained_variance: float
    component_cap_binds: bool
    n_observations: int
    n_tasks: int
    partial_r_squared: float
    estimates: pd.DataFrame


def composition_only_api_bounds(
    consumer_artifact_shares: np.ndarray,
    api_artifact_shares: np.ndarray,
    consumer_automation: float,
) -> tuple[float, float]:
    """Sharp API automation interval under common artifact propensities.

    Artifact-specific automation propensities are unrestricted in [0, 1],
    but are required to be common across platforms. The observed consumer
    automation marginal is imposed exactly.
    """
    consumer = np.asarray(consumer_artifact_shares, dtype=float)
    api = np.asarray(api_artifact_shares, dtype=float)
    if consumer.ndim != 1 or api.ndim != 1 or consumer.shape != api.shape:
        raise ValueError("artifact shares must be same-length vectors")
    if np.any(consumer < 0) or np.any(api < 0):
        raise ValueError("artifact shares must be nonnegative")
    if not np.isclose(consumer.sum(), 1) or not np.isclose(api.sum(), 1):
        raise ValueError("artifact shares must each sum to one")
    if not 0 <= consumer_automation <= 1:
        raise ValueError("consumer automation must lie in [0, 1]")
    constraints = consumer.reshape(1, -1)
    rhs = np.array([consumer_automation])
    lower = linprog(
        api,
        A_eq=constraints,
        b_eq=rhs,
        bounds=(0, 1),
        method="highs",
    )
    upper = linprog(
        -api,
        A_eq=constraints,
        b_eq=rhs,
        bounds=(0, 1),
        method="highs",
    )
    if not lower.success or not upper.success:
        raise RuntimeError("composition-only linear program failed")
    return float(lower.fun), float(-upper.fun)


def minimum_within_artifact_platform_gap(
    consumer_artifact_shares: np.ndarray,
    api_artifact_shares: np.ndarray,
    consumer_automation: float,
    api_automation: float,
) -> float:
    """Sharp minimum of the largest conditional platform difference."""
    consumer = np.asarray(consumer_artifact_shares, dtype=float)
    api = np.asarray(api_artifact_shares, dtype=float)
    if consumer.ndim != 1 or api.ndim != 1 or consumer.shape != api.shape:
        raise ValueError("artifact shares must be same-length vectors")
    if not np.isclose(consumer.sum(), 1) or not np.isclose(api.sum(), 1):
        raise ValueError("artifact shares must each sum to one")
    if not 0 <= consumer_automation <= 1 or not 0 <= api_automation <= 1:
        raise ValueError("automation shares must lie in [0, 1]")
    categories = len(consumer)
    objective = np.zeros(2 * categories + 1)
    objective[-1] = 1.0
    equality = np.zeros((2, 2 * categories + 1))
    equality[0, :categories] = api
    equality[1, categories : 2 * categories] = consumer
    rhs = np.array([api_automation, consumer_automation])
    inequality = np.zeros((2 * categories, 2 * categories + 1))
    # m_A - m_C <= delta and m_C - m_A <= delta.
    for index in range(categories):
        inequality[2 * index, index] = 1.0
        inequality[2 * index, categories + index] = -1.0
        inequality[2 * index, -1] = -1.0
        inequality[2 * index + 1, index] = -1.0
        inequality[2 * index + 1, categories + index] = 1.0
        inequality[2 * index + 1, -1] = -1.0
    result = linprog(
        objective,
        A_ub=inequality,
        b_ub=np.zeros(2 * categories),
        A_eq=equality,
        b_eq=rhs,
        bounds=[(0, 1)] * (2 * categories) + [(0, 1)],
        method="highs",
    )
    if not result.success:
        raise RuntimeError("within-artifact gap linear program failed")
    return float(result.fun)


def extract_artifact_task_context(
    source: str | Path | pd.DataFrame,
) -> pd.DataFrame:
    """Extract task automation, usage, and normalized artifact compositions."""
    raw = (
        source.copy()
        if isinstance(source, pd.DataFrame)
        else pd.read_csv(source, low_memory=False)
    )
    required = {
        "date_start",
        "date_end",
        "geo_id",
        "geo_level",
        "category_name",
        "hierarchy_level",
        "metric_id",
        "value",
        "node_name",
        "node_external_id",
    }
    missing = sorted(required.difference(raw.columns))
    if missing:
        raise ValueError(f"monthly AEI columns missing: {missing}")
    rows = raw[
        raw["geo_id"].eq("GLOBAL")
        & raw["geo_level"].eq("global")
        & raw["category_name"].eq("onet")
        & raw["hierarchy_level"].eq(0)
    ].copy()
    artifact_metrics = sorted(
        metric
        for metric in rows["metric_id"].dropna().unique()
        if str(metric).startswith("artifact_")
    )
    if not artifact_metrics:
        raise ValueError("no artifact metrics found")
    required_metrics = {
        "pct",
        "collaboration_bucket_automation_pct",
        "collaboration_bucket_augmentation_pct",
        *artifact_metrics,
    }
    rows = rows[rows["metric_id"].isin(required_metrics)]
    pivot = rows.pivot_table(
        index=[
            "date_start",
            "date_end",
            "node_external_id",
            "node_name",
        ],
        columns="metric_id",
        values="value",
        aggfunc="mean",
    ).reset_index().rename_axis(columns=None)
    pivot = pivot.dropna(subset=sorted(required_metrics)).copy()
    denominator = (
        pivot["collaboration_bucket_automation_pct"]
        + pivot["collaboration_bucket_augmentation_pct"]
    )
    pivot = pivot[denominator > 0].copy()
    pivot["auto_share"] = (
        pivot["collaboration_bucket_automation_pct"] / denominator
    )
    pivot["usage"] = pivot["pct"] / 100.0
    artifact_sum = pivot[artifact_metrics].sum(axis=1)
    pivot = pivot[artifact_sum > 0].copy()
    for metric in artifact_metrics:
        pivot[f"share__{metric}"] = pivot[metric] / artifact_sum
    pivot["structured_artifact_share"] = sum(
        pivot[f"share__{metric}"]
        for metric in artifact_metrics
        if metric in STRUCTURED_ARTIFACTS
    )
    return pivot.rename(
        columns={
            "node_external_id": "task_id",
            "node_name": "task",
        }
    )


def _task_computer_flags(w6: str | Path | pd.DataFrame) -> pd.DataFrame:
    data = w6.copy() if isinstance(w6, pd.DataFrame) else pd.read_csv(w6)
    required = {"task_id", "soc"}
    missing = sorted(required.difference(data.columns))
    if missing:
        raise ValueError(f"W6 computer flag columns missing: {missing}")
    data = data.copy()
    data["task_id"] = _normalize_task_id(data["task_id"])
    data["computer_math"] = data["soc"].astype(str).str.startswith("15-")
    return (
        data.groupby("task_id", as_index=False)["computer_math"]
        .max()
    )


def build_artifact_context_gap(
    consumer: str | Path | pd.DataFrame,
    api: str | Path | pd.DataFrame,
    w6: str | Path | pd.DataFrame,
) -> tuple[pd.DataFrame, list[str]]:
    """Build matched task-month gaps and platform artifact profiles."""
    c = extract_artifact_task_context(consumer)
    a = extract_artifact_task_context(api)
    c_artifacts = sorted(
        column.removeprefix("share__")
        for column in c.columns
        if column.startswith("share__")
    )
    a_artifacts = sorted(
        column.removeprefix("share__")
        for column in a.columns
        if column.startswith("share__")
    )
    if c_artifacts != a_artifacts:
        raise ValueError("consumer and API artifact metrics differ")
    keys = ["date_start", "date_end", "task_id"]
    both = c.merge(a, on=keys, suffixes=("_consumer", "_api"))
    both["usage_share_consumer"] = both.groupby("date_start")[
        "usage_consumer"
    ].transform(lambda values: values / values.sum())
    both["usage_share_api"] = both.groupby("date_start")[
        "usage_api"
    ].transform(lambda values: values / values.sum())
    usage_sum = both["usage_share_api"] + both["usage_share_consumer"]
    both["platform_tilt"] = both["usage_share_api"] / usage_sum
    both["automation_gap"] = (
        both["auto_share_api"] - both["auto_share_consumer"]
    )
    both["structured_artifact_difference"] = (
        both["structured_artifact_share_api"]
        - both["structured_artifact_share_consumer"]
    )
    squared = np.zeros(len(both))
    absolute = np.zeros(len(both))
    for metric in c_artifacts:
        consumer_share = both[f"share__{metric}_consumer"].to_numpy(float)
        api_share = both[f"share__{metric}_api"].to_numpy(float)
        squared += (np.sqrt(api_share) - np.sqrt(consumer_share)) ** 2
        absolute += np.abs(api_share - consumer_share)
    both["artifact_hellinger"] = np.sqrt(0.5 * squared)
    # Under a composition-only representation with a platform-invariant
    # artifact-specific automation propensity in [0, 1], the largest
    # possible signed platform gap is the total-variation distance.
    both["artifact_total_variation"] = 0.5 * absolute
    both["artifact_context_residual_lower"] = (
        both["automation_gap"] - both["artifact_total_variation"]
    )
    both["artifact_composition_rejected_task"] = (
        both["artifact_context_residual_lower"] > 0
    ).astype(float)
    conditional_bounds = []
    for _, row in both.iterrows():
        consumer_profile = np.array(
            [row[f"share__{metric}_consumer"] for metric in c_artifacts]
        )
        api_profile = np.array(
            [row[f"share__{metric}_api"] for metric in c_artifacts]
        )
        conditional_bounds.append(
            composition_only_api_bounds(
                consumer_profile,
                api_profile,
                float(row["auto_share_consumer"]),
            )
        )
    both["artifact_lp_api_lower"] = [
        bound[0] for bound in conditional_bounds
    ]
    both["artifact_lp_api_upper"] = [
        bound[1] for bound in conditional_bounds
    ]
    both["artifact_lp_context_residual_lower"] = (
        both["auto_share_api"] - both["artifact_lp_api_upper"]
    )
    both["artifact_lp_above_interval"] = (
        both["artifact_lp_context_residual_lower"] > 1e-8
    ).astype(float)
    both["artifact_lp_below_interval"] = (
        both["artifact_lp_api_lower"] - both["auto_share_api"] > 1e-8
    ).astype(float)
    both["artifact_minimum_within_platform_gap"] = [
        minimum_within_artifact_platform_gap(
            np.array(
                [row[f"share__{metric}_consumer"] for metric in c_artifacts]
            ),
            np.array(
                [row[f"share__{metric}_api"] for metric in c_artifacts]
            ),
            float(row["auto_share_consumer"]),
            float(row["auto_share_api"]),
        )
        for _, row in both.iterrows()
    ]
    both["task_id"] = _normalize_task_id(both["task_id"])
    weights = build_external_task_id_weights(w6)
    flags = _task_computer_flags(w6)
    both = both.merge(weights, on="task_id", how="left")
    both = both.merge(flags, on="task_id", how="left")
    both["computer_math"] = both["computer_math"].eq(True)
    return both, c_artifacts


def _artifact_pca_scores(
    frame: pd.DataFrame,
    artifact_metrics: list[str],
    *,
    variance_target: float,
    max_components: int | None = 12,
) -> tuple[pd.DataFrame, int, float, bool]:
    if not 0 < variance_target <= 1:
        raise ValueError("variance_target must be in (0, 1]")
    consumer = np.column_stack(
        [
            np.sqrt(frame[f"share__{metric}_consumer"].to_numpy(float))
            for metric in artifact_metrics
        ]
    )
    api = np.column_stack(
        [
            np.sqrt(frame[f"share__{metric}_api"].to_numpy(float))
            for metric in artifact_metrics
        ]
    )
    stacked = np.vstack([consumer, api])
    centered = stacked - stacked.mean(axis=0)
    _, singular_values, vt = np.linalg.svd(centered, full_matrices=False)
    variance = singular_values**2
    cumulative = np.cumsum(variance) / variance.sum()
    required = int(np.searchsorted(cumulative, variance_target) + 1)
    component_limit = vt.shape[0] if max_components is None else max_components
    n_components = min(required, component_limit, vt.shape[0])
    explained_variance = float(cumulative[n_components - 1])
    component_cap_binds = required > n_components
    loadings = vt[:n_components].T
    consumer_scores = consumer @ loadings
    api_scores = api @ loadings
    output = frame.copy()
    for index in range(n_components):
        output[f"artifact_pc_diff_{index + 1}"] = (
            api_scores[:, index] - consumer_scores[:, index]
        )
    return output, n_components, explained_variance, component_cap_binds


def fit_artifact_adjusted_gap(
    gaps: pd.DataFrame,
    artifact_metrics: list[str],
    *,
    variance_target: float = 0.90,
    lower: float = 0.05,
    upper: float = 0.95,
    exclude_computer_math: bool = False,
    max_components: int | None = 12,
) -> ArtifactAdjustedResult:
    """Estimate month gaps at equal API and consumer artifact profiles."""
    sample = overlap_sample(gaps, lower, upper)
    if exclude_computer_math:
        sample = sample[~sample["computer_math"]].copy()
    (
        sample,
        n_components,
        explained_variance,
        component_cap_binds,
    ) = _artifact_pca_scores(
        sample,
        artifact_metrics,
        variance_target=variance_target,
        max_components=max_components,
    )
    dates = sorted(sample["date_start"].unique())
    design = pd.DataFrame(index=sample.index)
    month_columns = []
    for date in dates:
        name = f"month__{date}"
        design[name] = sample["date_start"].eq(date).astype(float)
        month_columns.append(name)
    pc_columns = [
        f"artifact_pc_diff_{index + 1}"
        for index in range(n_components)
    ]
    for column in pc_columns:
        design[column] = sample[column]
    model = sm.OLS(sample["automation_gap"], design).fit(
        cov_type="cluster",
        cov_kwds={"groups": sample["task_id"]},
    )
    restricted = sm.OLS(
        sample["automation_gap"], design[month_columns]
    ).fit()
    partial_r_squared = max(
        0.0,
        1.0 - model.ssr / restricted.ssr,
    )
    confidence = model.conf_int()
    estimates = []
    for column, date in zip(month_columns, dates):
        estimates.append(
            {
                "date_start": date,
                "coefficient": float(model.params[column]),
                "standard_error": float(model.bse[column]),
                "p_value": float(model.pvalues[column]),
                "ci_low": float(confidence.loc[column, 0]),
                "ci_high": float(confidence.loc[column, 1]),
            }
        )
    return ArtifactAdjustedResult(
        variance_target=variance_target,
        n_components=n_components,
        explained_variance=explained_variance,
        component_cap_binds=component_cap_binds,
        n_observations=int(model.nobs),
        n_tasks=int(sample["task_id"].nunique()),
        partial_r_squared=float(partial_r_squared),
        estimates=pd.DataFrame(estimates),
    )


def clustered_task_bootstrap_mean(
    frame: pd.DataFrame,
    value_col: str,
    *,
    weight_col: str | None = None,
    draws: int = 1999,
    seed: int = 20260729,
) -> dict:
    """Bootstrap a mean by resampling task identifiers."""
    columns = ["task_id", value_col]
    if weight_col:
        columns.append(weight_col)
    data = frame[columns].dropna().copy()
    tasks = data["task_id"].drop_duplicates().to_numpy()
    if len(tasks) == 0:
        raise ValueError("no tasks to bootstrap")

    if weight_col is None:
        data["_numerator"] = data[value_col]
        data["_denominator"] = 1.0
    else:
        data["_numerator"] = data[value_col] * data[weight_col]
        data["_denominator"] = data[weight_col]
    aggregates = data.groupby("task_id").agg(
        numerator=("_numerator", "sum"),
        denominator=("_denominator", "sum"),
    ).reindex(tasks)
    numerators = aggregates["numerator"].to_numpy(float)
    denominators = aggregates["denominator"].to_numpy(float)
    if denominators.sum() <= 0:
        raise ValueError("nonpositive total bootstrap weight")
    point = float(numerators.sum() / denominators.sum())
    rng = np.random.default_rng(seed)
    bootstrap = np.empty(draws)
    for draw in range(draws):
        selected = rng.integers(0, len(tasks), size=len(tasks))
        bootstrap[draw] = (
            numerators[selected].sum() / denominators[selected].sum()
        )
    low, high = np.nanquantile(bootstrap, [0.025, 0.975])
    return {
        "estimate": point,
        "ci_low": float(low),
        "ci_high": float(high),
        "n_tasks": int(len(tasks)),
    }


def clustered_task_bootstrap_quantile(
    frame: pd.DataFrame,
    value_col: str,
    *,
    quantile: float = 0.5,
    draws: int = 1999,
    seed: int = 20260729,
) -> dict:
    """Bootstrap a quantile after collapsing repeated rows by task."""
    if not 0 <= quantile <= 1:
        raise ValueError("quantile must lie in [0, 1]")
    data = frame[["task_id", value_col]].dropna()
    values = data.groupby("task_id")[value_col].mean().to_numpy(float)
    if len(values) == 0:
        raise ValueError("no tasks to bootstrap")
    point = float(np.quantile(values, quantile))
    rng = np.random.default_rng(seed)
    bootstrap = np.empty(draws)
    for draw in range(draws):
        selected = rng.integers(0, len(values), size=len(values))
        bootstrap[draw] = np.quantile(values[selected], quantile)
    low, high = np.quantile(bootstrap, [0.025, 0.975])
    return {
        "estimate": point,
        "ci_low": float(low),
        "ci_high": float(high),
        "n_tasks": int(len(values)),
    }
