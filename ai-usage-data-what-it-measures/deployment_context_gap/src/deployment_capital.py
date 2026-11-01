"""Empirical tools for the deployment-capital paper.

The module keeps the public-data estimands deliberately descriptive.  API and
consumer traffic are selected deployment contexts, not randomized treatments.
"""

from __future__ import annotations

from dataclasses import dataclass
from io import BytesIO
from pathlib import Path
from typing import Iterable
from zipfile import ZipFile

import numpy as np
import pandas as pd
from scipy import stats
import statsmodels.formula.api as smf
from statsmodels.stats.multitest import multipletests
from statsmodels.stats.sandwich_covariance import cov_cluster_2groups

from .task_parity import _norm_text


AUTOMATION_MODES = {"directive", "feedback loop", "feedback_loop"}
AUGMENTATION_MODES = {
    "task iteration", "task_iteration", "validation", "learning",
}
HATCH_GROWTH_FILE = "HATCH_growth_characteristics.csv"
VERIFIABLE_KEYWORDS = {
    "program", "software", "code", "debug", "database", "query",
    "calculat", "comput", "spreadsheet", "data entry", "test plan",
}
UNVERIFIABLE_KEYWORDS = {
    "advis", "counsel", "teach", "instruct", "mentor", "negotiat",
    "persuad", "coordinate", "supervis", "confer with",
}


@dataclass(frozen=True)
class GapEstimate:
    estimand: str
    estimate: float
    ci_low: float
    ci_high: float
    n_tasks: int
    weight_coverage: float


def _weighted_mean(values: pd.Series, weights: pd.Series) -> float:
    valid = values.notna() & weights.notna() & (weights >= 0)
    if not valid.any() or weights.loc[valid].sum() <= 0:
        return float("nan")
    return float(
        np.average(values.loc[valid].astype(float), weights=weights.loc[valid])
    )


def _legacy_mean_facet(
    global_rows: pd.DataFrame,
    facet: str,
    variable: str,
    name: str,
) -> pd.DataFrame:
    rows = global_rows[
        (global_rows["facet"] == facet)
        & (global_rows["variable"] == variable)
    ][["cluster_name", "value"]].copy()
    rows["task_norm"] = _norm_text(rows["cluster_name"])
    return (
        rows.groupby("task_norm", as_index=False)["value"]
        .mean()
        .rename(columns={"value": name})
    )


def extract_legacy_task_context(source: str | Path | pd.DataFrame) -> pd.DataFrame:
    """Extract task automation counts and covariates from a legacy AEI file."""
    raw = (
        source.copy()
        if isinstance(source, pd.DataFrame)
        else pd.read_csv(source, low_memory=False)
    )
    required = {"geography", "facet", "variable", "cluster_name", "value"}
    missing = sorted(required.difference(raw.columns))
    if missing:
        raise ValueError(f"legacy AEI columns missing: {missing}")
    global_rows = raw[raw["geography"].eq("global")].copy()
    collab = global_rows[
        global_rows["facet"].eq("onet_task::collaboration")
        & global_rows["variable"].eq("onet_task_collaboration_count")
    ].copy()
    if collab.empty:
        raise ValueError("no global task collaboration counts")
    parts = collab["cluster_name"].str.rsplit("::", n=1, expand=True)
    collab["task"] = parts[0]
    collab["mode"] = parts[1].str.lower()
    pivot = collab.pivot_table(
        index="task", columns="mode", values="value", aggfunc="sum", fill_value=0
    )
    auto_cols = [column for column in pivot if column in AUTOMATION_MODES]
    aug_cols = [column for column in pivot if column in AUGMENTATION_MODES]
    auto = pivot[auto_cols].sum(axis=1)
    aug = pivot[aug_cols].sum(axis=1)
    frame = pd.DataFrame(
        {
            "task": pivot.index,
            "auto_count": auto.to_numpy(float),
            "aug_count": aug.to_numpy(float),
        }
    )
    frame["task_norm"] = _norm_text(frame["task"])
    frame = frame.groupby("task_norm", as_index=False).agg(
        task=("task", "first"),
        auto_count=("auto_count", "sum"),
        aug_count=("aug_count", "sum"),
    )
    frame["usage"] = frame["auto_count"] + frame["aug_count"]
    frame = frame[frame["usage"] > 0].copy()
    frame["auto_share"] = frame["auto_count"] / frame["usage"]

    facets = [
        (
            "onet_task::human_only_time",
            "onet_task_human_only_time_mean",
            "human_only_time",
        ),
        (
            "onet_task::human_education_years",
            "onet_task_human_education_years_mean",
            "human_education_years",
        ),
    ]
    for facet, variable, name in facets:
        frame = frame.merge(
            _legacy_mean_facet(global_rows, facet, variable, name),
            on="task_norm",
            how="left",
        )

    success = global_rows[
        global_rows["facet"].eq("onet_task::task_success")
        & global_rows["variable"].eq("onet_task_task_success_count")
    ][["cluster_name", "value"]].copy()
    if not success.empty:
        parts = success["cluster_name"].str.rsplit("::", n=1, expand=True)
        success["task_norm"] = _norm_text(parts[0])
        success["answer"] = parts[1].str.lower()
        success = success[success["answer"].isin(["yes", "no"])]
        success_wide = success.pivot_table(
            index="task_norm",
            columns="answer",
            values="value",
            aggfunc="sum",
            fill_value=0,
        )
        yes = success_wide["yes"] if "yes" in success_wide else 0.0
        no = success_wide["no"] if "no" in success_wide else 0.0
        denominator = yes + no
        success_out = pd.DataFrame(
            {
                "task_norm": success_wide.index,
                "task_success": np.where(denominator > 0, yes / denominator, np.nan),
            }
        )
        frame = frame.merge(success_out, on="task_norm", how="left")
    else:
        frame["task_success"] = np.nan
    return frame.reset_index(drop=True)


def build_external_task_weights(w6: str | Path | pd.DataFrame) -> pd.DataFrame:
    """Build task weights from OES wage bills and O*NET importance."""
    data = w6.copy() if isinstance(w6, pd.DataFrame) else pd.read_csv(w6)
    required = {
        "task_norm", "soc", "importance", "hourly_wage", "employment",
    }
    missing = sorted(required.difference(data.columns))
    if missing:
        raise ValueError(f"W6 columns missing: {missing}")
    data = data.copy()
    data["importance_filled"] = data["importance"].fillna(
        data["importance"].median()
    )
    within_soc = data.groupby("soc")["importance_filled"].transform("sum")
    data["task_labor_weight"] = (
        data["employment"] * data["importance_filled"] / within_soc
    )
    data["wage_bill_weight"] = (
        data["hourly_wage"] * data["task_labor_weight"]
    )
    output = data.groupby("task_norm", as_index=False).agg(
        wage_bill_weight=("wage_bill_weight", "sum"),
        task_labor_weight=("task_labor_weight", "sum"),
    )
    output["task_hourly_wage"] = (
        output["wage_bill_weight"] / output["task_labor_weight"]
    )
    output["wage_bill_weight"] /= output["wage_bill_weight"].sum()
    return output


def _normalize_task_id(values: pd.Series) -> pd.Series:
    numeric = pd.to_numeric(values, errors="coerce")
    normalized = values.astype(str).str.strip()
    integer = numeric.notna() & np.isclose(numeric, np.round(numeric))
    normalized.loc[integer] = numeric.loc[integer].round().astype("Int64").astype(str)
    return normalized


def build_external_task_id_weights(
    w6: str | Path | pd.DataFrame,
) -> pd.DataFrame:
    """Build the same external weights keyed by stable O*NET task ID."""
    data = w6.copy() if isinstance(w6, pd.DataFrame) else pd.read_csv(w6)
    required = {
        "task_id", "soc", "importance", "hourly_wage", "employment",
    }
    missing = sorted(required.difference(data.columns))
    if missing:
        raise ValueError(f"W6 task-ID columns missing: {missing}")
    data = data.copy()
    data["task_id"] = _normalize_task_id(data["task_id"])
    data["importance_filled"] = data["importance"].fillna(
        data["importance"].median()
    )
    within_soc = data.groupby("soc")["importance_filled"].transform("sum")
    data["task_labor_weight"] = (
        data["employment"] * data["importance_filled"] / within_soc
    )
    data["wage_bill_weight"] = (
        data["hourly_wage"] * data["task_labor_weight"]
    )
    output = data.groupby("task_id", as_index=False).agg(
        wage_bill_weight=("wage_bill_weight", "sum"),
        task_labor_weight=("task_labor_weight", "sum"),
    )
    output["task_hourly_wage"] = (
        output["wage_bill_weight"] / output["task_labor_weight"]
    )
    output["wage_bill_weight"] /= output["wage_bill_weight"].sum()
    return output


def build_legacy_context_gap(
    consumer: str | Path | pd.DataFrame,
    api: str | Path | pd.DataFrame,
    w6: str | Path | pd.DataFrame,
) -> pd.DataFrame:
    """Construct the same-task API-consumer comparison and external weights."""
    c = extract_legacy_task_context(consumer).set_index("task_norm")
    a = extract_legacy_task_context(api).set_index("task_norm")
    both = c.join(a, lsuffix="_consumer", rsuffix="_api", how="inner")
    if both.empty:
        raise ValueError("no common legacy tasks")
    both["usage_share_consumer"] = (
        both["usage_consumer"] / both["usage_consumer"].sum()
    )
    both["usage_share_api"] = both["usage_api"] / both["usage_api"].sum()
    denominator = both["usage_share_api"] + both["usage_share_consumer"]
    both["platform_tilt"] = both["usage_share_api"] / denominator
    both["automation_gap"] = (
        both["auto_share_api"] - both["auto_share_consumer"]
    )
    both["harmonic_overlap_weight"] = (
        2
        * both["usage_share_api"]
        * both["usage_share_consumer"]
        / denominator
    )
    both["joint_usage_weight"] = both["usage_api"] + both["usage_consumer"]
    weights = build_external_task_weights(w6).set_index("task_norm")
    return both.join(weights, how="left").reset_index()


def overlap_sample(
    gaps: pd.DataFrame,
    lower: float = 0.05,
    upper: float = 0.95,
) -> pd.DataFrame:
    """Apply the protocol's symmetric platform-tilt overlap restriction."""
    if not 0 <= lower < upper <= 1:
        raise ValueError("overlap bounds must satisfy 0 <= lower < upper <= 1")
    return gaps[gaps["platform_tilt"].between(lower, upper)].copy()


def bootstrap_gap(
    frame: pd.DataFrame,
    weight_col: str,
    *,
    draws: int = 1999,
    seed: int = 42,
) -> GapEstimate:
    """Task bootstrap for a weighted mean within-task automation gap."""
    data = frame[["automation_gap", weight_col]].dropna().copy()
    data = data[data[weight_col] >= 0]
    if data.empty or data[weight_col].sum() <= 0:
        raise ValueError(f"no positive {weight_col} observations")
    estimate = _weighted_mean(data["automation_gap"], data[weight_col])
    rng = np.random.default_rng(seed)
    n = len(data)
    boot = np.empty(draws)
    values = data["automation_gap"].to_numpy(float)
    weights = data[weight_col].to_numpy(float)
    for draw in range(draws):
        indices = rng.integers(0, n, n)
        sampled_weights = weights[indices]
        boot[draw] = np.average(
            values[indices], weights=sampled_weights
        )
    ci_low, ci_high = np.quantile(boot, [0.025, 0.975])
    coverage = float(data[weight_col].sum() / frame[weight_col].fillna(0).sum())
    return GapEstimate(
        estimand=weight_col,
        estimate=estimate,
        ci_low=float(ci_low),
        ci_high=float(ci_high),
        n_tasks=n,
        weight_coverage=coverage,
    )


def estimate_registered_legacy_gaps(
    gaps: pd.DataFrame,
    *,
    trims: Iterable[tuple[float, float]] = (
        (0.01, 0.99),
        (0.05, 0.95),
        (0.10, 0.90),
    ),
    draws: int = 1999,
    seed: int = 42,
) -> pd.DataFrame:
    """Estimate every registered trim-weight combination."""
    rows: list[dict] = []
    for lower, upper in trims:
        sample = overlap_sample(gaps, lower, upper)
        sample = sample.copy()
        sample["equal_task_weight"] = 1.0
        for weight_col in [
            "wage_bill_weight",
            "equal_task_weight",
            "harmonic_overlap_weight",
            "joint_usage_weight",
        ]:
            result = bootstrap_gap(
                sample, weight_col, draws=draws, seed=seed
            )
            rows.append(
                {
                    "trim_lower": lower,
                    "trim_upper": upper,
                    **result.__dict__,
                    "eligible_tasks": len(sample),
                    "wage_weight_match_rate": sample[
                        "wage_bill_weight"
                    ].notna().mean(),
                    "external_wage_bill_coverage": sample[
                        "wage_bill_weight"
                    ].fillna(0).sum(),
                }
            )
    return pd.DataFrame(rows)


def extract_monthly_task_context(
    source: str | Path | pd.DataFrame,
) -> pd.DataFrame:
    """Extract June-2026-schema task automation and usage percentages."""
    raw = (
        source.copy()
        if isinstance(source, pd.DataFrame)
        else pd.read_csv(source, low_memory=False)
    )
    required = {
        "date_start", "date_end", "geo_id", "geo_level", "category_name",
        "hierarchy_level", "metric_id", "value", "node_name",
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
    metrics = {
        "pct",
        "collaboration_bucket_automation_pct",
        "collaboration_bucket_augmentation_pct",
        "human_only_time_mean",
        "human_education_years_mean",
    }
    rows = rows[rows["metric_id"].isin(metrics)]
    pivot = rows.pivot_table(
        index=[
            "date_start", "date_end", "node_external_id", "node_name",
        ],
        columns="metric_id",
        values="value",
        aggfunc="mean",
    ).reset_index().rename_axis(columns=None)
    auto = pivot["collaboration_bucket_automation_pct"]
    aug = pivot["collaboration_bucket_augmentation_pct"]
    pivot["auto_share"] = auto / (auto + aug)
    pivot["usage"] = pivot["pct"] / 100.0
    pivot["task_norm"] = _norm_text(pivot["node_name"])
    return pivot.rename(
        columns={
            "node_external_id": "task_id",
            "node_name": "task",
        }
    )


def build_monthly_context_gap(
    consumer: str | Path | pd.DataFrame,
    api: str | Path | pd.DataFrame,
    w6: str | Path | pd.DataFrame,
) -> pd.DataFrame:
    """Construct task-level context gaps for each monthly-release period."""
    c = extract_monthly_task_context(consumer)
    a = extract_monthly_task_context(api)
    keys = ["date_start", "date_end", "task_id"]
    both = c.merge(a, on=keys, suffixes=("_consumer", "_api"))
    both["usage_share_consumer"] = both.groupby("date_start")[
        "usage_consumer"
    ].transform(lambda values: values / values.sum())
    both["usage_share_api"] = both.groupby("date_start")[
        "usage_api"
    ].transform(lambda values: values / values.sum())
    denominator = both["usage_share_api"] + both["usage_share_consumer"]
    both["platform_tilt"] = both["usage_share_api"] / denominator
    both["automation_gap"] = (
        both["auto_share_api"] - both["auto_share_consumer"]
    )
    both["harmonic_overlap_weight"] = (
        2
        * both["usage_share_api"]
        * both["usage_share_consumer"]
        / denominator
    )
    both["joint_usage_weight"] = (
        both["usage_share_api"] + both["usage_share_consumer"]
    )
    both["task_norm"] = both["task_norm_consumer"]
    both["task_id"] = _normalize_task_id(both["task_id"])
    weights = build_external_task_id_weights(w6)
    return both.merge(weights, on="task_id", how="left")


def classify_verifiability(task: str) -> str:
    """Apply the frozen transparent keyword classification from W7e."""
    text = str(task).lower()
    if any(keyword in text for keyword in VERIFIABLE_KEYWORDS):
        return "verifiable"
    if any(keyword in text for keyword in UNVERIFIABLE_KEYWORDS):
        return "unverifiable"
    return "middle"


def platform_covariate_balance(
    gaps: pd.DataFrame,
    covariates: Iterable[str],
    *,
    lower: float = 0.05,
    upper: float = 0.95,
) -> pd.DataFrame:
    """Compare platform-traffic-weighted covariates before and after trimming."""
    rows = []
    for label, frame in [
        ("all common tasks", gaps),
        ("overlap tasks", overlap_sample(gaps, lower, upper)),
    ]:
        for covariate in covariates:
            data = frame[
                [
                    covariate,
                    "usage_share_api",
                    "usage_share_consumer",
                ]
            ].dropna()
            standard_deviation = data[covariate].std(ddof=0)
            api_mean = _weighted_mean(
                data[covariate], data["usage_share_api"]
            )
            consumer_mean = _weighted_mean(
                data[covariate], data["usage_share_consumer"]
            )
            rows.append(
                {
                    "sample": label,
                    "covariate": covariate,
                    "api_mean": api_mean,
                    "consumer_mean": consumer_mean,
                    "standardized_difference": (
                        (api_mean - consumer_mean) / standard_deviation
                        if standard_deviation > 0
                        else np.nan
                    ),
                    "n_tasks": len(data),
                    "coverage": len(data) / len(frame),
                }
            )
    return pd.DataFrame(rows)


def load_hatch_growth(source: str | Path | pd.DataFrame) -> pd.DataFrame:
    """Load and harmonize the HATCH 2.0 growth-characteristics file."""
    if isinstance(source, pd.DataFrame):
        raw = source.copy()
    else:
        path = Path(source)
        if path.suffix.lower() == ".zip":
            with ZipFile(path) as archive:
                raw = pd.read_csv(BytesIO(archive.read(HATCH_GROWTH_FILE)))
        else:
            raw = pd.read_csv(path)
    required = {
        "technology", "country", "Logistic Fit", "logistic goodness",
        "Capacity_Average", "Need for Customization", "Complexity",
        "Granularity Numerical", "dem", "Number of Points", "Category Type",
    }
    missing = sorted(required.difference(raw.columns))
    if missing:
        raise ValueError(f"HATCH columns missing: {missing}")
    data = raw.copy()
    numeric_map = {
        "Logistic Fit": "logistic_k",
        "logistic goodness": "logistic_r2",
        "Capacity_Average": "capacity",
        "Number of Points": "n_points",
        "Granularity Numerical": "first_commercial_price",
    }
    for source_column, target in numeric_map.items():
        data[target] = pd.to_numeric(data[source_column], errors="coerce")
    data["democracy"] = data["dem"].map(
        {"Democracy": 1.0, "Not Democracy": 0.0}
    )
    customization = (
        data["Need for Customization"]
        .astype(str)
        .str.lower()
        .str.replace("-", " ", regex=False)
    )
    data["customization"] = np.select(
        [
            customization.str.startswith("standardized"),
            customization.str.startswith("mass customized"),
            customization.str.startswith("customized"),
        ],
        [0.0, 0.5, 1.0],
        default=np.nan,
    )
    complexity = data["Complexity"].astype(str).str.lower()
    data["complexity"] = np.select(
        [
            complexity.str.startswith("simple"),
            complexity.str.startswith("design"),
            complexity.str.startswith("complex"),
        ],
        [0.0, 0.5, 1.0],
        default=np.nan,
    )
    data["log_coarseness"] = np.where(
        data["first_commercial_price"] > 0,
        np.log(data["first_commercial_price"]),
        np.nan,
    )
    data["technology_family"] = data["Category Type"].astype(str)
    return data


def registered_hatch_sample(
    data: pd.DataFrame,
    friction: str,
) -> pd.DataFrame:
    """Apply the locked HATCH quality filter and standardize regressors."""
    if friction not in {"customization", "complexity", "log_coarseness"}:
        raise ValueError(f"unknown deployment friction: {friction}")
    needed = [
        "logistic_k", "logistic_r2", "capacity", friction, "country",
        "technology", "n_points", "technology_family",
    ]
    sample = data[
        data["logistic_r2"].ge(0.95)
        & data["logistic_k"].between(0, 1, inclusive="neither")
    ].dropna(subset=needed).copy()
    if sample.empty:
        raise ValueError("HATCH registered sample is empty")
    for source, target in [
        ("capacity", "capacity_z"),
        (friction, "friction_z"),
        ("n_points", "n_points_z"),
    ]:
        standard_deviation = sample[source].std(ddof=0)
        if not np.isfinite(standard_deviation) or standard_deviation <= 0:
            raise ValueError(f"cannot standardize HATCH variable: {source}")
        sample[target] = (
            sample[source] - sample[source].mean()
        ) / standard_deviation
    sample["capacity_x_friction"] = (
        sample["capacity_z"] * sample["friction_z"]
    )
    sample["log_k"] = np.log(sample["logistic_k"])
    return sample


def fit_hatch_interaction(
    sample: pd.DataFrame,
    *,
    outcome: str = "logistic_k",
    omit_family: str | None = None,
    country_fixed_effects: bool = True,
    cluster: str = "two_way",
) -> dict:
    """Fit the locked state-capacity by deployment-friction specification."""
    data = sample.copy()
    if omit_family is not None:
        data = data[data["technology_family"] != omit_family].copy()
    controls = ["capacity_z", "capacity_x_friction", "n_points_z"]
    # Democracy is country-level and therefore exactly absorbed by country
    # fixed effects. It enters only the no-country-FE robustness model.
    if not country_fixed_effects and data["democracy"].notna().any():
        controls.append("democracy")
    fixed_effects = ["C(technology)"]
    if country_fixed_effects:
        fixed_effects.append("C(country)")
    formula = f"{outcome} ~ " + " + ".join(controls + fixed_effects)
    model = smf.ols(formula, data=data, missing="drop").fit()
    used = data.loc[model.model.data.row_labels].copy()
    name = "capacity_x_friction"
    index = list(model.params.index).index(name)
    country_groups = pd.factorize(used["country"])[0]
    technology_groups = pd.factorize(used["technology"])[0]
    if cluster == "two_way":
        covariance, _, _ = cov_cluster_2groups(
            model, country_groups, technology_groups
        )
        cluster_count = min(
            used["country"].nunique(), used["technology"].nunique()
        )
    elif cluster == "country":
        covariance = model.get_robustcov_results(
            cov_type="cluster", groups=country_groups
        ).cov_params()
        cluster_count = used["country"].nunique()
    elif cluster == "technology":
        covariance = model.get_robustcov_results(
            cov_type="cluster", groups=technology_groups
        ).cov_params()
        cluster_count = used["technology"].nunique()
    else:
        raise ValueError(f"unknown clustering rule: {cluster}")
    variance = float(covariance[index, index])
    standard_error = float(np.sqrt(variance)) if variance >= 0 else np.nan
    coefficient = float(model.params[name])
    degrees_freedom = max(cluster_count - 1, 1)
    statistic = coefficient / standard_error
    p_value = float(
        2 * stats.t.sf(abs(statistic), df=degrees_freedom)
    )
    critical = float(stats.t.ppf(0.975, df=degrees_freedom))
    return {
        "outcome": outcome,
        "omit_family": omit_family or "none",
        "country_fixed_effects": country_fixed_effects,
        "cluster": cluster,
        "coefficient": coefficient,
        "standard_error": standard_error,
        "p_value": p_value,
        "ci_low": coefficient - critical * standard_error,
        "ci_high": coefficient + critical * standard_error,
        "n_obs": int(model.nobs),
        "n_countries": int(used["country"].nunique()),
        "n_technologies": int(used["technology"].nunique()),
        "r_squared": float(model.rsquared),
    }


def estimate_registered_hatch_interactions(
    data: pd.DataFrame,
) -> tuple[pd.DataFrame, pd.DataFrame]:
    """Run primary HATCH tests and registered robustness specifications."""
    frictions = ["customization", "complexity", "log_coarseness"]
    primary_rows = []
    robustness_rows = []
    samples: dict[str, pd.DataFrame] = {}
    for friction in frictions:
        sample = registered_hatch_sample(data, friction)
        samples[friction] = sample
        result = fit_hatch_interaction(sample)
        primary_rows.append({"friction": friction, **result})
    primary = pd.DataFrame(primary_rows)
    primary["holm_p_value"] = multipletests(
        primary["p_value"], method="holm"
    )[1]

    for friction, sample in samples.items():
        for outcome in ["log_k"]:
            robustness_rows.append(
                {
                    "friction": friction,
                    "specification": "log outcome",
                    **fit_hatch_interaction(sample, outcome=outcome),
                }
            )
        for cluster in ["country", "technology"]:
            robustness_rows.append(
                {
                    "friction": friction,
                    "specification": f"{cluster} clustering",
                    **fit_hatch_interaction(sample, cluster=cluster),
                }
            )
        robustness_rows.append(
            {
                "friction": friction,
                "specification": "no country fixed effects",
                **fit_hatch_interaction(
                    sample, country_fixed_effects=False
                ),
            }
        )
        for family in sorted(sample["technology_family"].unique()):
            robustness_rows.append(
                {
                    "friction": friction,
                    "specification": "leave one family out",
                    **fit_hatch_interaction(sample, omit_family=family),
                }
            )
    return primary, pd.DataFrame(robustness_rows)
