"""Strictly recursive model selection across real-time productivity vintages.

Additive extension of :mod:`src.real_time_productivity`.  That module's
``vintage_model_path`` fits both models' innovation variances on the *whole*
vintage and then scores historical forecasts, so a forecast dated 1985 is made
with variances that saw 1995.  Here every forecast origin re-estimates from its
own history via :func:`src.additive_growth.compare_recursive_performance`, and
every vintage sees only its own published levels.  Nothing in this module reads
a vintage other than the one being scored.

Results-repo copy: every entry point takes ``scorer_options`` (passed to
:mod:`src.additive_growth`, e.g. ``{"prior": "absolute"}`` to reproduce the
original scale-dependent scorer).  Tasks carry the options as an optional fifth
element.  Nothing else is changed.
"""

from __future__ import annotations

from multiprocessing import Pool

import numpy as np
import pandas as pd

from src.additive_growth import (
    compare_predictive_performance,
    compare_recursive_performance,
    prepare_annual_series,
)
from src.real_time_productivity import annual_series_for_vintage


HORIZON = 10
MIN_TRAIN_OBSERVATIONS = 30


def vintage_record(
    task: tuple[str, pd.Series, int, int],
) -> dict[str, float | int | str]:
    """Score one vintage under strict recursion and under vintage-wide fitting.

    ``task`` is ``(vintage_label, annual_series, horizon, min_train)``.  It is a
    single positional argument so the function can be mapped over a process
    pool.  The vintage-wide comparison is restricted to the origins the
    recursive comparison could evaluate, which isolates the parameter
    look-ahead from the difference in evaluable sample.
    """

    label, series, horizon, min_train, *rest = task
    options = rest[0] if rest else {}
    recursive = compare_recursive_performance(
        series, horizon=horizon, min_train_observations=min_train, **options
    )
    origins = recursive.scores["origin_year"]
    vintage_fitted = compare_predictive_performance(series, horizon=horizon, **options)
    matched = vintage_fitted.scores[vintage_fitted.scores["origin_year"].isin(origins)]

    return {
        "vintage": label,
        "latest_complete_year": int(series.index.max()),
        "n_annual_observations": int(len(series)),
        "n_origins": int(len(recursive.scores)),
        "first_origin_year": int(origins.min()),
        "last_origin_year": int(origins.max()),
        "last_target_year": int(recursive.scores["target_year"].max()),
        "log_bf_recursive": recursive.cumulative_log_bayes_factor,
        "posterior_weight_recursive": recursive.posterior_weight_additive,
        "additive_rmse_recursive": recursive.additive_rmse,
        "geometric_rmse_recursive": recursive.geometric_rmse,
        "log_bf_vintage_fitted_matched": float(matched["log_bayes_increment"].sum()),
        "log_bf_vintage_fitted_all": vintage_fitted.cumulative_log_bayes_factor,
    }


def recursive_selection_path(
    vintages: pd.DataFrame,
    *,
    horizon: int = HORIZON,
    min_train_observations: int = MIN_TRAIN_OBSERVATIONS,
    processes: int = 1,
    scorer_options: dict | None = None,
) -> pd.DataFrame:
    """Re-select between the additive and geometric models inside every vintage.

    Vintages are scored independently, so the row for vintage ``t`` does not
    depend on which other vintages are present in ``vintages``.
    """

    tasks = []
    for vintage in vintages.columns:
        series = annual_series_for_vintage(vintages, vintage)
        if series.notna().sum() < min_train_observations + horizon + 1:
            continue
        tasks.append(
            (str(vintage), series, horizon, min_train_observations, scorer_options or {})
        )
    if not tasks:
        raise ValueError("no vintage has enough observations to score")

    if processes > 1:
        with Pool(processes) as pool:
            rows = pool.map(vintage_record, tasks)
    else:
        rows = [vintage_record(task) for task in tasks]

    path = pd.DataFrame(rows)
    path["leakage_log_bf"] = (
        path["log_bf_vintage_fitted_matched"] - path["log_bf_recursive"]
    )
    return path


def vintage_origin_records(task: tuple[str, pd.Series, int, int]) -> pd.DataFrame:
    """Return every recursive forecast origin scored inside one vintage.

    ``task`` matches :func:`vintage_record`'s signature so both can be mapped
    over a process pool.  ``n_history_observations`` records how many finite
    annual observations the origin was estimated on, which is exactly the
    quantity ``min_train_observations`` gates on.
    """

    label, series, horizon, min_train, *rest = task
    options = rest[0] if rest else {}
    scores = compare_recursive_performance(
        series, horizon=horizon, min_train_observations=min_train, **options
    ).scores
    available = prepare_annual_series(series, normalize=False).notna().cumsum()
    return scores.assign(
        vintage=label,
        n_history_observations=scores["origin_year"].map(available).astype(int),
    )


def vintage_origin_panel(
    vintages: pd.DataFrame,
    *,
    horizon: int = HORIZON,
    min_train_observations: int = MIN_TRAIN_OBSERVATIONS,
    processes: int = 1,
    scorer_options: dict | None = None,
) -> pd.DataFrame:
    """Score every (vintage, forecast origin) pair once.

    Because an origin's parameters are estimated on its own history alone, its
    log Bayes increment does not depend on ``min_train_observations`` — that
    argument only decides which origins are admitted.  Building the panel at the
    most permissive setting therefore lets every stricter setting be recovered
    by filtering, with no re-estimation.
    """

    tasks = []
    for vintage in vintages.columns:
        series = annual_series_for_vintage(vintages, vintage)
        if series.notna().sum() < min_train_observations + horizon + 1:
            continue
        tasks.append(
            (str(vintage), series, horizon, min_train_observations, scorer_options or {})
        )
    if not tasks:
        raise ValueError("no vintage has enough observations to score")

    if processes > 1:
        with Pool(processes) as pool:
            frames = pool.map(vintage_origin_records, tasks)
    else:
        frames = [vintage_origin_records(task) for task in tasks]
    return pd.concat(frames, ignore_index=True)


def path_from_panel(
    panel: pd.DataFrame,
    *,
    min_train_observations: int = MIN_TRAIN_OBSERVATIONS,
    window: int | None = None,
) -> pd.DataFrame:
    """Aggregate the origin panel into a per-vintage selection path.

    ``window`` keeps only each vintage's most recent ``window`` forecast
    origins, so 1990s history drops out of late vintages once enough origins
    have accumulated; ``None`` reproduces the expanding-window statistic.  A
    vintage with fewer origins than ``window`` is unaffected by the window.
    """

    if window is not None and window < 1:
        raise ValueError("window must be positive")
    eligible = panel[panel["n_history_observations"] >= min_train_observations]

    rows = []
    for label in panel["vintage"].drop_duplicates():
        group = eligible[eligible["vintage"] == label].sort_values("origin_year")
        if window is not None:
            group = group.tail(window)
        if group.empty:
            continue
        rows.append(
            {
                "vintage": label,
                "n_origins": int(len(group)),
                "first_origin_year": int(group["origin_year"].min()),
                "last_origin_year": int(group["origin_year"].max()),
                "last_target_year": int(group["target_year"].max()),
                "log_bf_recursive": float(group["log_bayes_increment"].sum()),
            }
        )
    if not rows:
        raise ValueError("no vintage retains an origin under these settings")
    return pd.DataFrame(rows)


def selected_additive(path: pd.DataFrame, *, threshold: float = 0.0) -> pd.Series:
    """Selection indicator: additive wins when its log Bayes factor clears ``threshold``."""

    return path["log_bf_recursive"] > threshold


def selection_runs(path: pd.DataFrame, *, threshold: float = 0.0) -> pd.DataFrame:
    """Partition the vintage path into maximal runs of a single selected model."""

    if path.empty:
        raise ValueError("selection path is empty")
    selected = selected_additive(path, threshold=threshold).to_numpy()
    boundaries = np.flatnonzero(np.diff(selected)) + 1
    starts = np.concatenate(([0], boundaries))
    ends = np.concatenate((boundaries, [len(selected)]))

    margin = (path["log_bf_recursive"] - threshold).abs()
    rows = []
    for episode, (start, end) in enumerate(zip(starts, ends)):
        rows.append(
            {
                "episode": episode,
                "selected_model": "additive" if selected[start] else "geometric",
                "start_vintage": path.iloc[start]["vintage"],
                "end_vintage": path.iloc[end - 1]["vintage"],
                "n_vintages": int(end - start),
                "is_reversal": episode > 0,
                # How far from the threshold the episode ever gets: an episode
                # that never clears a log point is a knife-edge crossing.
                "max_margin": float(margin.iloc[start:end].max()),
            }
        )
    return pd.DataFrame(rows)


def durable_selection_vintage(
    path: pd.DataFrame, *, threshold: float = 0.0
) -> str | None:
    """Earliest vintage whose additive selection is never overturned afterwards.

    Returns ``None`` when the final vintage does not select the additive model,
    in which case no vintage in the sample is durable.
    """

    if path.empty:
        raise ValueError("selection path is empty")
    selected = selected_additive(path, threshold=threshold).to_numpy()
    overturned = np.flatnonzero(~selected)
    if len(overturned) == 0:
        return str(path.iloc[0]["vintage"])
    last_overturned = int(overturned[-1])
    if last_overturned == len(selected) - 1:
        return None
    return str(path.iloc[last_overturned + 1]["vintage"])


def threshold_sensitivity(
    path: pd.DataFrame, thresholds: tuple[float, ...]
) -> pd.DataFrame:
    """Trace the durable-selection vintage and reversal count against the threshold."""

    rows = []
    for threshold in thresholds:
        runs = selection_runs(path, threshold=threshold)
        selected = selected_additive(path, threshold=threshold)
        rows.append(
            {
                "log_bf_threshold": float(threshold),
                "durable_additive_vintage": durable_selection_vintage(
                    path, threshold=threshold
                ),
                "n_vintages_additive": int(selected.sum()),
                "share_vintages_additive": float(selected.mean()),
                "n_reversals": int(len(runs) - 1),
                "final_vintage_selects_additive": bool(selected.iloc[-1]),
            }
        )
    result = pd.DataFrame(rows)
    # Preserve ``None`` as the documented no-durable-vintage sentinel.
    # Recent pandas versions otherwise infer a mixed string/None column as
    # strings plus NaN, changing the public return contract.
    result["durable_additive_vintage"] = pd.Series(
        [row["durable_additive_vintage"] for row in rows], dtype=object
    )
    return result
