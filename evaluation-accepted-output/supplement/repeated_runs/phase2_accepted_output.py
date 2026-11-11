"""Phase-II accepted-output measurement and identification utilities.

The functions deliberately separate finite-roster descriptions, predictive
comparisons, and causal claims.  Realized tokens are an outcome of execution,
not an assigned treatment in the public METR releases.
"""

from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
import json
from math import comb, log
from pathlib import Path
from typing import Iterable

import numpy as np
import pandas as pd
from scipy.optimize import minimize
from scipy.special import betaln, expit, gammaln
from sklearn.linear_model import LogisticRegression
from sklearn.metrics import brier_score_loss, log_loss
from sklearn.preprocessing import SplineTransformer


REQUIRED_FIELDS = {
    "task_id", "task_family", "run_id", "alias", "model",
    "score_binarized", "fatal_error_from", "human_minutes", "task_source",
    "generation_cost", "time_limit", "started_at", "completed_at",
    "tokens_count", "scaffold",
}


def family_is_holdout(task_family: str, version: str = "V1_1") -> bool:
    digest = sha256(f"METR_PHASE2_{version}|{task_family}".encode()).hexdigest()
    return int(digest, 16) % 5 == 0


def load_runs(path: Path | str, *, source_version: str) -> pd.DataFrame:
    rows = [json.loads(line) for line in Path(path).read_text().splitlines() if line]
    frame = pd.DataFrame(rows)
    missing = REQUIRED_FIELDS - set(frame.columns)
    if missing:
        raise ValueError(f"missing required fields: {sorted(missing)}")
    if frame["run_id"].isna().any() or frame["run_id"].duplicated().any():
        raise ValueError("run_id must be complete and unique")
    if not frame["score_binarized"].isin([0, 1]).all():
        raise ValueError("score_binarized must be binary")
    out = frame.copy()
    out["source_version"] = source_version
    out["is_ai_agent"] = out["alias"].ne("human")
    out["holdout"] = out["task_family"].astype(str).map(
        lambda x: family_is_holdout(x, source_version.replace(".", "_"))
    )
    out["fatal_error"] = out["fatal_error_from"].notna()
    out["wall_time_seconds"] = (
        pd.to_numeric(out["completed_at"], errors="coerce")
        - pd.to_numeric(out["started_at"], errors="coerce")
    ) / 1000.0
    out.loc[out["wall_time_seconds"].lt(0), "wall_time_seconds"] = np.nan
    return out


def build_four_attempt_panel(ai_runs: pd.DataFrame) -> pd.DataFrame:
    required = {"task_id", "alias", "scaffold", "run_id", "started_at", "score_binarized"}
    if not required.issubset(ai_runs):
        raise ValueError("missing four-attempt fields")
    frame = ai_runs.loc[ai_runs["is_ai_agent"]].copy()
    frame["_start_missing"] = frame["started_at"].isna()
    frame["_start"] = pd.to_numeric(frame["started_at"], errors="coerce").fillna(np.inf)
    keys = ["task_id", "alias", "scaffold"]
    frame = frame.sort_values(keys + ["_start_missing", "_start", "run_id"])
    frame["cell_runs"] = frame.groupby(keys, observed=True, dropna=False)["run_id"].transform("size")
    frame["attempt_index"] = frame.groupby(keys, observed=True, dropna=False).cumcount() + 1
    frame = frame.loc[frame["cell_runs"].ge(4) & frame["attempt_index"].le(4)].copy()
    frame["cell_id"] = (
        frame["task_id"].astype(str) + "||" + frame["alias"].astype(str)
        + "||" + frame["scaffold"].astype(str)
    )
    counts = frame.groupby("cell_id")["run_id"].size()
    if not counts.eq(4).all():
        raise AssertionError("four-attempt panel is not balanced")
    return frame.drop(columns=["_start_missing", "_start"]).reset_index(drop=True)


def _curve_once(panel: pd.DataFrame) -> pd.DataFrame:
    y = panel.pivot(index="cell_id", columns="attempt_index", values="score_binarized")
    p1 = float(y[1].mean())
    rows = []
    prev_u = 0.0
    prev_cost = 0.0
    cost = panel.assign(cost0=panel["generation_cost"].fillna(0)).pivot(
        index="cell_id", columns="attempt_index", values="cost0"
    ).cumsum(axis=1)
    for k in range(1, 5):
        u = float(y.loc[:, :k].max(axis=1).mean())
        iid = 1.0 - (1.0 - p1) ** k
        if 0 < p1 < 1 and u < 1:
            meff = log(1.0 - u) / log(1.0 - p1)
        elif u == 1 and p1 > 0:
            meff = np.inf
        else:
            meff = np.nan
        s = y.loc[:, :k].sum(axis=1).to_numpy(float)
        es, es2 = float(s.mean()), float(np.square(s).mean())
        pz = es * es / es2 if es2 > 0 else 0.0
        mean_cost = float(cost[k].mean())
        marginal = u - prev_u
        marginal_cost = mean_cost - prev_cost
        rows.append({
            "attempts_allowed": k, "eligible_cells": len(y),
            "first_attempt_success": p1, "observed_union_success": u,
            "pooled_iid_union": iid, "union_minus_iid": u - iid,
            "all_fail_excess": (1.0 - u) - (1.0 - p1) ** k,
            "marginal_accepted_output": marginal,
            "effective_independent_attempts": meff,
            "effective_attempt_ratio": meff / k if np.isfinite(meff) else meff,
            "paley_zygmund_union_lower_bound": pz,
            "mean_cumulative_cost_zero_missing": mean_cost,
            "cost_coverage": float(panel.loc[panel["attempt_index"].le(k), "generation_cost"].notna().mean()),
            "marginal_cost_per_incremental_solved_cell": (
                marginal_cost / marginal if marginal > 0 else np.inf
            ),
        })
        prev_u, prev_cost = u, mean_cost
    return pd.DataFrame(rows)


def retry_curve(panel: pd.DataFrame, *, draws: int = 2000, seed: int = 20260825) -> pd.DataFrame:
    point = _curve_once(panel)
    matrix = panel.pivot(index="cell_id", columns="attempt_index", values="score_binarized")
    family_map = panel[["cell_id", "task_family"]].drop_duplicates().set_index("cell_id")
    matrix["task_family"] = family_map.loc[matrix.index, "task_family"].astype(str)
    family_names = np.array(sorted(matrix["task_family"].unique()))
    rng = np.random.default_rng(seed)
    metrics = {k: [] for k in range(1, 5)}
    # Cache sufficient statistics by family. This implements a genuine cluster
    # bootstrap without repeatedly materializing tens of thousands of rows.
    stats = {}
    for fam in family_names:
        block = matrix.loc[matrix["task_family"].eq(fam), [1, 2, 3, 4]]
        stats[fam] = (len(block), float(block[1].sum()),
                      np.array([block.loc[:, :k].max(axis=1).sum() for k in range(1, 5)]))
    for _ in range(draws):
        sampled = rng.choice(family_names, len(family_names), replace=True)
        n = sum(stats[f][0] for f in sampled)
        p1 = sum(stats[f][1] for f in sampled) / n
        unions = sum((stats[f][2] for f in sampled), start=np.zeros(4)) / n
        for k, union in enumerate(unions, 1):
            excess = (1-union) - (1-p1)**k
            meff = log(1-union)/log(1-p1) if 0 < p1 < 1 and union < 1 else np.nan
            metrics[k].append((excess, meff/k))
    for idx, row in point.iterrows():
        vals = np.asarray(metrics[int(row["attempts_allowed"])], float)
        point.loc[idx, "all_fail_excess_boot_low"] = np.nanquantile(vals[:, 0], .025)
        point.loc[idx, "all_fail_excess_boot_high"] = np.nanquantile(vals[:, 0], .975)
        left = (np.sum(vals[:, 0] <= 0) + 1) / (len(vals) + 1)
        right = (np.sum(vals[:, 0] >= 0) + 1) / (len(vals) + 1)
        point.loc[idx, "all_fail_excess_boot_p_two_sided"] = min(1.0, 2 * min(left, right))
        point.loc[idx, "effective_ratio_boot_low"] = np.nanquantile(vals[:, 1], .025)
        point.loc[idx, "effective_ratio_boot_high"] = np.nanquantile(vals[:, 1], .975)
    return point


def exact_order_test(panel: pd.DataFrame) -> dict[str, float | int | str]:
    """Exact conditional randomization test for adjacent equal outcomes.

    Conditional on the success total in each four-run cell, independent and
    exchangeable labels have a known small support.  Polynomial convolution
    produces the exact finite-sample reference distribution.
    """
    y = panel.pivot(index="cell_id", columns="attempt_index", values="score_binarized")
    observed = int((y.to_numpy()[:, 1:] == y.to_numpy()[:, :-1]).sum())
    totals = y.sum(axis=1).astype(int).value_counts().to_dict()
    distribution = np.array([1.0])
    shift = 3 * (totals.get(0, 0) + totals.get(4, 0))
    for total, probs in ((1, np.array([0.0, .5, .5])), (2, np.array([1/3, 1/3, 1/3])), (3, np.array([0.0, .5, .5]))):
        for _ in range(totals.get(total, 0)):
            distribution = np.convolve(distribution, probs)
    reference_mean = shift + float(np.dot(np.arange(len(distribution)), distribution))
    cutoff = max(0, observed - shift)
    p_upper = float(distribution[cutoff:].sum()) if cutoff < len(distribution) else 0.0
    return {
        "cells": len(y), "observed_adjacent_equal": observed,
        "conditional_null_mean": reference_mean, "exact_upper_tail_p": p_upper,
        "test": "EXACT_CONDITIONAL_ORDER_RANDOMIZATION",
    }


def dependence_moments(panel: pd.DataFrame) -> pd.DataFrame:
    y = panel.pivot(index="cell_id", columns="attempt_index", values="score_binarized")
    f = 1.0 - y
    rows = []
    for i in range(1, 5):
        for j in range(i + 1, 5):
            rows.append({"attempt_left": i, "attempt_right": j,
                         "failure_correlation": float(f[i].corr(f[j])),
                         "joint_failure": float((f[i] * f[j]).mean())})
    return pd.DataFrame(rows)


def _beta_binomial_logpmf(s: np.ndarray, n: int, alpha: float, beta: float) -> np.ndarray:
    return (gammaln(n + 1) - gammaln(s + 1) - gammaln(n - s + 1)
            + betaln(s + alpha, n - s + beta) - betaln(alpha, beta))


def beta_binomial_holdout(panel: pd.DataFrame) -> pd.DataFrame:
    counts = panel.groupby(["cell_id", "holdout"], observed=True)["score_binarized"].sum().reset_index()
    train = counts.loc[~counts["holdout"], "score_binarized"].to_numpy(float)
    test = counts.loc[counts["holdout"], "score_binarized"].to_numpy(float)
    p = float(train.mean() / 4)
    bin_ll = (test * np.log(p) + (4 - test) * np.log1p(-p)
              + np.array([log(comb(4, int(s))) for s in test])).sum()

    def objective(z: np.ndarray) -> float:
        return -float(_beta_binomial_logpmf(train, 4, np.exp(z[0]), np.exp(z[1])).sum())
    fit = minimize(objective, np.log([max(.1, 10*p), max(.1, 10*(1-p))]),
                   method="L-BFGS-B", bounds=[(-12, 12), (-12, 12)])
    alpha, beta = np.exp(fit.x)
    bb_ll = float(_beta_binomial_logpmf(test, 4, alpha, beta).sum())
    return pd.DataFrame([{
        "development_cells": len(train), "holdout_cells": len(test),
        "binomial_p": p, "beta_alpha": alpha, "beta_beta": beta,
        "beta_binomial_rho": 1.0 / (alpha + beta + 1.0),
        "holdout_binomial_log_loss_per_cell": -bin_ll / len(test),
        "holdout_beta_binomial_log_loss_per_cell": -bb_ll / len(test),
        "relative_improvement": (bb_ll - bin_ll) / (-bin_ll),
        "fit_success": bool(fit.success),
    }])


def _design_matrices(frame: pd.DataFrame, model: str, train_mask: np.ndarray):
    work = frame.copy()
    cats = ["alias", "scaffold", "task_source"]
    dummies = pd.get_dummies(work[cats].astype(str), prefix=cats, dtype=float)
    train_cols = [c for c in dummies if dummies.loc[train_mask, c].sum() > 0]
    dummies = dummies.reindex(columns=train_cols, fill_value=0)
    lh = np.log(work["human_minutes"].astype(float).to_numpy())
    lt = np.log(work["tokens_count"].astype(float).to_numpy())
    def standardize(x):
        mean, sd = float(x[train_mask].mean()), float(x[train_mask].std())
        return (x - mean) / (sd if sd > 0 else 1.0)
    xh, xt = standardize(lh), standardize(lt)
    parts = [dummies.to_numpy(), xh[:, None]]
    if model in {"M2", "M3", "M4"}:
        parts.append(xt[:, None])
    if model == "M3":
        supported = []
        for prefix in ("alias_", "scaffold_"):
            for col in [c for c in dummies if c.startswith(prefix)]:
                z = dummies[col].to_numpy()
                if z[train_mask].sum() and z[~train_mask].sum():
                    supported.append((z * xt)[:, None])
        if supported:
            parts.extend(supported)
    if model == "M4":
        spline = SplineTransformer(n_knots=4, degree=3, include_bias=False)
        spline.fit(lh[train_mask, None])
        parts.append(spline.transform(lh[:, None]))
    return np.column_stack(parts)


def _fit_predictions(frame: pd.DataFrame, model: str) -> np.ndarray:
    train = ~frame["holdout"].to_numpy(bool)
    y = frame["score_binarized"].to_numpy(int)
    if model == "M0":
        return np.full(len(frame), y[train].mean())
    X = _design_matrices(frame, model, train)
    fit = LogisticRegression(C=1.0, max_iter=1000, solver="lbfgs")
    fit.fit(X[train], y[train])
    return fit.predict_proba(X)[:, 1]


def predictive_tournament(ai_runs: pd.DataFrame, *, draws: int = 2000, seed: int = 20260825):
    support = ai_runs.loc[
        ai_runs["is_ai_agent"] & ai_runs["tokens_count"].gt(0)
        & ai_runs["human_minutes"].gt(0)
    ].copy().reset_index(drop=True)
    predictions = support[["run_id", "task_family", "holdout", "score_binarized"]].copy()
    rows = []
    for model in ("M0", "M1", "M2", "M3", "M4"):
        pred = np.clip(_fit_predictions(support, model), 1e-8, 1 - 1e-8)
        predictions[model] = pred
        h = support["holdout"].to_numpy(bool)
        y = support.loc[h, "score_binarized"].to_numpy(int)
        rows.append({"model": model, "development_runs": int((~h).sum()),
                     "holdout_runs": int(h.sum()), "holdout_log_loss": log_loss(y, pred[h]),
                     "holdout_brier": brier_score_loss(y, pred[h])})
    scores = pd.DataFrame(rows)
    hold = predictions.loc[predictions["holdout"]].copy()
    y = hold["score_binarized"].to_numpy(float)
    losses = {}
    for model in ("M1", "M2", "M3"):
        p = np.clip(hold[model].to_numpy(float), 1e-8, 1 - 1e-8)
        losses[model] = -(y*np.log(p) + (1-y)*np.log1p(-p))
    families = np.array(sorted(hold["task_family"].astype(str).unique()))
    byfam = {f: np.flatnonzero(hold["task_family"].astype(str).to_numpy() == f) for f in families}
    rng = np.random.default_rng(seed)
    comp_rows = []
    for base, added in (("M1", "M2"), ("M2", "M3")):
        delta = losses[base] - losses[added]
        point = float(delta.mean())
        boot = []
        for _ in range(draws):
            selected = rng.choice(families, len(families), replace=True)
            idx = np.concatenate([byfam[f] for f in selected])
            boot.append(float(delta[idx].mean()))
        low, high = np.quantile(boot, [.025, .975])
        base_ll = float(losses[base].mean())
        comp_rows.append({"comparison": f"{added}_vs_{base}", "mean_logloss_gain": point,
                          "relative_logloss_gain": point/base_ll,
                          "cluster_boot_low": low, "cluster_boot_high": high,
                          "promotion_1pct_and_positive_ci": bool(point/base_ll >= .01 and low > 0)})
    comparisons = pd.DataFrame(comp_rows)
    return support, scores, comparisons, predictions


def within_cell_resource_slope(ai_runs: pd.DataFrame, *, draws: int = 2000,
                               seed: int = 20260825) -> pd.DataFrame:
    """Descriptive within-cell linear-probability slope on realized tokens."""
    work = ai_runs.loc[ai_runs["is_ai_agent"] & ai_runs["tokens_count"].gt(0)].copy()
    keys = ["task_id", "alias", "scaffold"]
    work["log_tokens"] = np.log(work["tokens_count"].astype(float))
    work["x"] = work["log_tokens"] - work.groupby(keys, observed=True)["log_tokens"].transform("mean")
    work["y"] = work["score_binarized"] - work.groupby(keys, observed=True)["score_binarized"].transform("mean")
    work = work.loc[work.groupby(keys, observed=True)["run_id"].transform("size").ge(2)]
    numerator = float((work["x"] * work["y"]).sum())
    denominator = float(np.square(work["x"]).sum())
    slope = numerator / denominator
    families = np.array(sorted(work["task_family"].astype(str).unique()))
    stats = {f: (float((g["x"]*g["y"]).sum()), float(np.square(g["x"]).sum()))
             for f, g in work.groupby(work["task_family"].astype(str))}
    rng = np.random.default_rng(seed)
    boot = []
    for _ in range(draws):
        sample = rng.choice(families, len(families), replace=True)
        num = sum(stats[f][0] for f in sample)
        den = sum(stats[f][1] for f in sample)
        boot.append(num/den if den > 0 else np.nan)
    low, high = np.nanquantile(boot, [.025, .975])
    return pd.DataFrame([{
        "runs": len(work), "cells": work.groupby(keys, observed=True).ngroups,
        "linear_probability_slope_per_log_token": slope,
        "descriptive_output_semielasticity_at_mean": slope / work["score_binarized"].mean(),
        "family_cluster_boot_low": low, "family_cluster_boot_high": high,
        "evidence_class": "DESCRIPTIVE_WITHIN_CELL_REALIZED_RESOURCE_ASSOCIATION",
        "causal_status": "NOT_IDENTIFIED_STOPPING_REALLOCATION_AND_REVERSE_CAUSALITY",
    }])


def randomized_resource_identification_witness() -> pd.DataFrame:
    rows = []
    joint = {(0, 0): .4, (0, 1): .1, (1, 0): .1, (1, 1): .4}
    for (r, y), probability in joint.items():
        rows.append({"resource": r, "success": y, "observed_probability": probability,
                     "model_A_resource_causes_success": probability,
                     "model_B_success_causes_resource": probability,
                     "model_A_ATE": .6, "model_B_ATE": 0.0})
    return pd.DataFrame(rows)


def exchangeable_union_bounds(k: int, p: float, rho: float) -> tuple[float, float]:
    if k < 1 or not 0 <= p <= 1 or not 0 <= rho <= 1:
        raise ValueError("invalid bound inputs")
    es = k * p
    es2 = k*p + k*(k-1)*(p*p + rho*p*(1-p))
    return ((es*es/es2 if es2 > 0 else 0.0), min(es, 1.0))


def holm_adjust(pvalues: Iterable[float]) -> list[float]:
    values = np.asarray(list(pvalues), float)
    order = np.argsort(values)
    adjusted = np.empty(len(values))
    running = 0.0
    for rank, idx in enumerate(order):
        running = max(running, (len(values)-rank)*values[idx])
        adjusted[idx] = min(1.0, running)
    return adjusted.tolist()
