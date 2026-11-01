"""
Task-level cost-parity dataset and regression (Workstream 6 / JMP track).

Builds the task-level dataset behind the cost-parity diffusion analysis:
AEI task usage and time facets -> O*NET task statements (SOC codes,
importance) -> OES occupation wages/employment -> parity gap and
footprint-normalized usage intensity. Then the within-occupation
regression of usage on the parity gap.

Pre-registered specification: notes/PAPER_NOTES.md section 6 (W6).
Used by notebooks/20_task_parity.py.
"""

import logging
import re
from typing import Dict, Optional

import numpy as np
import pandas as pd

logger = logging.getLogger(__name__)


def _norm_text(s: pd.Series) -> pd.Series:
    """Normalize task text for exact-match merging."""
    return (s.astype(str).str.lower().str.strip()
            .str.replace(r"\s+", " ", regex=True)
            .str.rstrip("."))


def extract_aei_task_facets(raw: pd.DataFrame) -> pd.DataFrame:
    """
    One row per O*NET task from the AEI raw file (global geography):
    usage_count, usage_pct, human_only_time, human_with_ai_time (means),
    task_success_pct.
    """
    g = raw[raw["geography"] == "global"]

    def facet_var(facet: str, variable: str, name: str) -> pd.DataFrame:
        sub = g[(g["facet"] == facet) & (g["variable"] == variable)].copy()
        # Some vintages (e.g. Feb 2026) append '::value' to cluster names
        # on the time facets — strip it for cross-vintage stability.
        sub["cluster_name"] = sub["cluster_name"].str.replace(
            r"::value$", "", regex=True)
        out = sub[["cluster_name", "value"]].rename(columns={"value": name})
        return out.groupby("cluster_name", as_index=False)[name].mean()

    usage = facet_var("onet_task", "onet_task_pct", "usage_pct").merge(
        facet_var("onet_task", "onet_task_count", "usage_count"),
        on="cluster_name", how="outer")
    t_human = facet_var("onet_task::human_only_time",
                        "onet_task_human_only_time_mean", "human_only_time")
    # Units (verified against the published AEI report: "AI reduces task
    # time by 80% on average"): human_only_time is in HOURS,
    # human_with_ai_time in MINUTES. Convert both to minutes here so the
    # rest of the pipeline uses one unit.
    t_human["human_only_time"] = t_human["human_only_time"] * 60.0
    t_ai = facet_var("onet_task::human_with_ai_time",
                     "onet_task_human_with_ai_time_mean", "human_with_ai_time")

    # task_success cluster names carry a '::yes/::no/::not_classified'
    # suffix; success rate = yes / (yes + no) by counts.
    sc = g[(g["facet"] == "onet_task::task_success")
           & (g["variable"] == "onet_task_task_success_count")].copy()
    parts = sc["cluster_name"].str.rsplit("::", n=1, expand=True)
    sc["task_base"], sc["outcome"] = parts[0], parts[1]
    pivot = sc.pivot_table(index="task_base", columns="outcome",
                           values="value", aggfunc="sum")
    yes = pivot.get("yes", pd.Series(dtype=float))
    no = pivot.get("no", pd.Series(dtype=float))
    success = pd.DataFrame({
        "cluster_name": pivot.index,
        "task_success_pct": (yes.reindex(pivot.index).fillna(0)
                             / (yes.reindex(pivot.index).fillna(0)
                                + no.reindex(pivot.index).fillna(0))
                             * 100.0).values,
    })

    df = usage.merge(t_human, on="cluster_name", how="left") \
              .merge(t_ai, on="cluster_name", how="left") \
              .merge(success, on="cluster_name", how="left") \
              .rename(columns={"cluster_name": "task"})
    df["task_norm"] = _norm_text(df["task"])
    logger.info("AEI task facets: %d tasks, %d with both time measures",
                len(df), df[["human_only_time", "human_with_ai_time"]]
                .notna().all(axis=1).sum())
    return df


def merge_tasks_to_occupations(
    task_df: pd.DataFrame,
    task_statements: pd.DataFrame,
    task_ratings: Optional[pd.DataFrame] = None,
) -> pd.DataFrame:
    """
    Merge AEI tasks to O*NET task statements (exact match on normalized
    text). Adds soc (6-digit), onet_soc (8-digit), and task importance
    (O*NET Task Ratings, Scale ID 'IM') when provided. Tasks mapping to
    multiple occupations are kept once per occupation (a task can
    legitimately belong to several SOCs); usage is NOT split — the
    within-occupation estimator uses relative variation, and duplicated
    tasks are absorbed by clustering at the task level if needed.
    Reports (does not drop silently) the merge rate.
    """
    stmts = task_statements.rename(columns={
        "O*NET-SOC Code": "onet_soc", "Task": "task_text", "Task ID": "task_id",
    })[["onet_soc", "task_text", "task_id"]].copy()
    stmts["task_norm"] = _norm_text(stmts["task_text"])
    stmts["soc"] = stmts["onet_soc"].str[:7]

    merged = task_df.merge(stmts, on="task_norm", how="left")
    merge_rate = merged["soc"].notna().mean()
    logger.info("Task->occupation merge rate: %.1f%%", 100 * merge_rate)

    if task_ratings is not None:
        imp = task_ratings[task_ratings["Scale ID"] == "IM"].rename(
            columns={"Task ID": "task_id", "Data Value": "importance"})
        imp = imp.groupby("task_id", as_index=False)["importance"].mean()
        merged = merged.merge(imp, on="task_id", how="left")

    merged.attrs["merge_rate"] = merge_rate
    return merged


def build_parity_dataset(
    tasks: pd.DataFrame,
    occ_wages: pd.DataFrame,
    ai_price_per_min: float = 0.01,
) -> pd.DataFrame:
    """
    Construct the estimation dataset.

    occ_wages: DataFrame [soc, hourly_wage, employment].
    Human cost per task = hourly_wage * human_only_time/60.
    AI cost per task = ai_price_per_min * human_with_ai_time (the constant
    scales out in logs; only relative variation matters — stated in spec).
    Footprint share = importance * occupation employment share, normalized
    to sum to 1 over the estimation sample.
    LHS = log(usage_pct / footprint_share).
    """
    df = tasks.dropna(subset=["soc"]).merge(occ_wages, on="soc", how="inner")
    # A 6-digit SOC with several 8-digit O*NET codes can list the same task
    # text more than once; such rows are exact within-group duplicates
    # (same usage and parity gap) and would double-count in the regression.
    if "task_norm" in df.columns:
        df = df.drop_duplicates(subset=["soc", "task_norm"])
    df = df.dropna(subset=["usage_pct", "human_only_time",
                           "human_with_ai_time", "hourly_wage"])
    df = df[(df["usage_pct"] > 0) & (df["human_only_time"] > 0)
            & (df["human_with_ai_time"] > 0)]

    df["human_cost"] = df["hourly_wage"] * df["human_only_time"] / 60.0
    df["ai_cost"] = ai_price_per_min * df["human_with_ai_time"]
    df["log_parity_gap"] = np.log(df["human_cost"] / df["ai_cost"])

    imp = df["importance"].fillna(df["importance"].median())
    emp_share = df["employment"] / df["employment"].sum()
    footprint = imp * emp_share
    df["footprint_share"] = footprint / footprint.sum()
    df["log_rel_usage"] = np.log(df["usage_pct"] / 100.0) - np.log(
        df["footprint_share"])

    return df.reset_index(drop=True)


def fit_parity_regression(
    df: pd.DataFrame,
    y_col: str = "log_rel_usage",
    x_col: str = "log_parity_gap",
    fe_col: str = "soc",
    controls: Optional[list] = None,
    cluster_col: str = "soc",
) -> Dict:
    """
    Within-FE OLS of y on x (+controls), cluster-robust SEs.

    FE absorbed by demeaning within fe_col groups (drops singleton groups,
    which carry no within variation). Cluster-robust (CR1) SEs by
    cluster_col via statsmodels.
    """
    import statsmodels.api as sm

    controls = controls or []
    cols = list(dict.fromkeys([y_col, x_col] + controls + [fe_col, cluster_col]))
    d = df[cols].dropna().copy()

    # drop singleton FE groups
    sizes = d.groupby(fe_col)[y_col].transform("size")
    d = d[sizes > 1]

    for c in [y_col, x_col] + controls:
        d[c + "_w"] = d[c] - d.groupby(fe_col)[c].transform("mean")

    X = sm.add_constant(d[[x_col + "_w"] + [c + "_w" for c in controls]])
    model = sm.OLS(d[y_col + "_w"], X).fit(
        cov_type="cluster", cov_kwds={"groups": d[cluster_col]})

    beta = model.params[x_col + "_w"]
    return {
        "beta": float(beta),
        "se": float(model.bse[x_col + "_w"]),
        "t": float(model.tvalues[x_col + "_w"]),
        "p": float(model.pvalues[x_col + "_w"]),
        "ci": [float(v) for v in model.conf_int().loc[x_col + "_w"]],
        "n": int(model.nobs),
        "n_groups": int(d[fe_col].nunique()),
        "r2_within": float(model.rsquared),
        "controls": controls,
        "model": model,
    }
