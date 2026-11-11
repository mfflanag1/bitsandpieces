#!/usr/bin/env python
"""Estimate feasible accepted-output routing policies in METR TH1.1."""

from __future__ import annotations

import argparse
import hashlib
from io import BytesIO
from itertools import combinations
import json
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np
import pandas as pd
import requests
from scipy.stats import beta


ROOT = Path(__file__).resolve().parent

from accepted_output_cost import (
    accepted_output_saving,
    optimal_route,
)


COMMIT = "52cb829c7a2efb2d659285c4b1768d191d97f8d2"
RELATIVE_PATH = "reports/time-horizon-1-1/data/raw/runs.jsonl"
URL = (
    "https://raw.githubusercontent.com/METR/eval-analysis-public/"
    f"{COMMIT}/{RELATIVE_PATH}"
)
EXPECTED_SHA256 = (
    "609f904f4b6ae32129388da89d036e00bac511ad94223d2be1e58fc2b45b55cd"
)
EXPECTED_ROWS = 24_008
SEED = 20_260_729
BOOTSTRAPS = 5_000
LCB_TAIL = 0.05
OUT = ROOT / "results"

POLICIES = (
    "human_only",
    "source_success_contingent",
    "perfect_outcome_information",
    "deploy_all_then_fallback",
    "human_benchmark_only",
    "repeated_task_plugin",
    "repeated_task_lcb90",
)

POLICY_LABELS = {
    "human_only": "Human only",
    "source_success_contingent": "Repository success-contingent",
    "perfect_outcome_information": "Perfect outcome information",
    "deploy_all_then_fallback": "Deploy all + fallback",
    "human_benchmark_only": "Human-cost signal only",
    "repeated_task_plugin": "Repeated-task validation",
    "repeated_task_lcb90": "Success-LCB routing",
}

FIGURE_LABELS = {
    "source_success_contingent": "Success-conditioned",
    "perfect_outcome_information": "Perfect information",
    "deploy_all_then_fallback": "Deploy + fallback",
    "human_benchmark_only": "Human-cost signal",
    "repeated_task_plugin": "Repeated-task",
    "repeated_task_lcb90": "Lower-bound routing",
}


def load_runs(path: Path | None) -> tuple[pd.DataFrame, str, int]:
    if path is None:
        response = requests.get(URL, timeout=120)
        response.raise_for_status()
        content = response.content
    else:
        content = path.read_bytes()
    digest = hashlib.sha256(content).hexdigest()
    if digest != EXPECTED_SHA256:
        raise RuntimeError(f"METR source digest changed: {digest}")
    frame = pd.read_json(BytesIO(content), lines=True)
    if len(frame) != EXPECTED_ROWS:
        raise RuntimeError(f"METR source row count changed: {len(frame)}")
    return frame, digest, len(content)


def analysis_sample(runs: pd.DataFrame) -> pd.DataFrame:
    sample = runs[
        runs["alias"].ne("human")
        & runs["generation_cost"].gt(0)
        & runs["score_binarized"].notna()
        & runs["human_source"].eq("baseline")
    ].copy()
    if sample.empty:
        raise RuntimeError("no measured-baseline positive-cost observations")
    return sample


def _success_lcb(successes: np.ndarray, trials: int) -> np.ndarray:
    lower = np.zeros_like(successes, dtype=float)
    positive = successes > 0
    lower[positive] = beta.ppf(
        LCB_TAIL,
        successes[positive],
        trials - successes[positive] + 1,
    )
    return lower


def build_task_cells(
    sample: pd.DataFrame,
    verification_share: float = 0,
    failed_work_salvage: float = 0,
) -> pd.DataFrame:
    """Return task-level costs for policies whose decisions precede outcomes."""
    rows: list[dict[str, float | int | str]] = []
    for alias, agent in sample.groupby("alias", sort=True):
        totals = (
            agent.groupby("task_id")
            .agg(
                successes=("score_binarized", "sum"),
                attempts=("score_binarized", "size"),
                total_attempt_cost=("generation_cost", "sum"),
            )
        )
        for task_id, task in agent.groupby("task_id", sort=True):
            y = task["score_binarized"].to_numpy(dtype=float)
            c = task["generation_cost"].to_numpy(dtype=float)
            h = float(task["human_cost"].iloc[0])
            n = len(task)
            if n < 2:
                raise RuntimeError(f"{alias}/{task_id} has fewer than two runs")
            if task["human_cost"].nunique() != 1:
                raise RuntimeError(f"{alias}/{task_id} has varying human cost")

            p = float(y.mean())
            mean_c = float(c.mean())
            verification_cost = verification_share * h
            realized_saving = accepted_output_saving(
                y,
                c,
                h,
                verification_cost=verification_cost,
                failed_work_salvage=failed_work_salvage,
            )

            prior_success = y.sum() - y
            prior_p = prior_success / (n - 1)
            prior_c = (c.sum() - c) / (n - 1)
            repeated_route = optimal_route(
                prior_p,
                prior_c,
                h,
                verification_cost=verification_cost,
                failed_work_salvage=failed_work_salvage,
            )
            lower_p = _success_lcb(prior_success, n - 1)
            lower_route = optimal_route(
                lower_p,
                prior_c,
                h,
                verification_cost=verification_cost,
                failed_work_salvage=failed_work_salvage,
            )

            other = totals.drop(index=task_id)
            pooled_p = float(other["successes"].sum() / other["attempts"].sum())
            pooled_c = float(
                other["total_attempt_cost"].sum() / other["attempts"].sum()
            )
            benchmark_route = bool(
                optimal_route(
                    pooled_p,
                    pooled_c,
                    h,
                    verification_cost=verification_cost,
                    failed_work_salvage=failed_work_salvage,
                )
            )

            source_cost = p * mean_c + (1 - p) * h
            outcome_oracle_cost = float(
                np.mean(h - np.maximum(realized_saving, 0))
            )
            deploy_all_cost = float(np.mean(h - realized_saving))
            benchmark_cost = float(
                np.mean(h - benchmark_route * realized_saving)
            )
            repeated_cost = float(
                np.mean(h - repeated_route * realized_saving)
            )
            lower_cost = float(np.mean(h - lower_route * realized_saving))

            rows.append(
                {
                    "alias": alias,
                    "task_id": task_id,
                    "task_family": task["task_family"].iloc[0],
                    "attempts": n,
                    "success_probability": p,
                    "attempt_cost": mean_c,
                    "human_cost": h,
                    "attempt_to_human_cost": mean_c / h,
                    "equal_task_weight": 1.0,
                    "invsqrt_task_weight": float(
                        task["invsqrt_task_weight"].sum()
                    ),
                    "human_only": h,
                    "source_success_contingent": source_cost,
                    "perfect_outcome_information": outcome_oracle_cost,
                    "deploy_all_then_fallback": deploy_all_cost,
                    "human_benchmark_only": benchmark_cost,
                    "repeated_task_plugin": repeated_cost,
                    "repeated_task_lcb90": lower_cost,
                    "benchmark_route_share": float(benchmark_route),
                    "repeated_route_share": float(np.mean(repeated_route)),
                    "lower_bound_route_share": float(np.mean(lower_route)),
                }
            )
    cells = pd.DataFrame(rows)
    cells["invsqrt_task_weight"] /= cells.groupby("alias")[
        "invsqrt_task_weight"
    ].transform("sum")
    return cells


def summarize_policies(cells: pd.DataFrame) -> pd.DataFrame:
    rows = []
    for alias, group in cells.groupby("alias", sort=True):
        for weighting in ("equal_task_weight", "invsqrt_task_weight"):
            weights = group[weighting].to_numpy(dtype=float)
            human_total = float(np.sum(weights * group["human_cost"]))
            for policy in POLICIES:
                policy_total = float(np.sum(weights * group[policy]))
                ratio = policy_total / human_total
                rows.append(
                    {
                        "alias": alias,
                        "weighting": weighting,
                        "policy": policy,
                        "cost_ratio": ratio,
                        "saving_share": 1 - ratio,
                    }
                )
    return pd.DataFrame(rows)


def bootstrap_primary(cells: pd.DataFrame) -> tuple[pd.DataFrame, pd.DataFrame]:
    rng = np.random.default_rng(SEED)
    draws = []
    summaries = []
    for alias, group in cells.groupby("alias", sort=True):
        group = group.reset_index(drop=True)
        n = len(group)
        selected = rng.integers(0, n, size=(BOOTSTRAPS, n))
        human = group["human_cost"].to_numpy()[selected].sum(axis=1)
        alias_draws = {"bootstrap": np.arange(BOOTSTRAPS), "alias": alias}
        for policy in POLICIES:
            cost = group[policy].to_numpy()[selected].sum(axis=1)
            alias_draws[policy] = cost / human
        draw_frame = pd.DataFrame(alias_draws)
        draws.append(draw_frame)
        for policy in POLICIES:
            summaries.append(
                {
                    "alias": alias,
                    "policy": policy,
                    "low": float(draw_frame[policy].quantile(0.025)),
                    "high": float(draw_frame[policy].quantile(0.975)),
                }
            )
        oracle_saving = human - (
            group["perfect_outcome_information"].to_numpy()[selected].sum(axis=1)
        )
        for policy in ("human_benchmark_only", "repeated_task_plugin"):
            policy_saving = human - group[policy].to_numpy()[selected].sum(axis=1)
            realization = np.divide(
                policy_saving,
                oracle_saving,
                out=np.full(BOOTSTRAPS, np.nan),
                where=oracle_saving > 0,
            )
            finite = realization[np.isfinite(realization)]
            summaries.append(
                {
                    "alias": alias,
                    "policy": f"{policy}_oracle_realization",
                    "low": float(np.quantile(finite, 0.025)),
                    "high": float(np.quantile(finite, 0.975)),
                }
            )
    return pd.concat(draws, ignore_index=True), pd.DataFrame(summaries)


def bootstrap_repeated_policy(
    sample: pd.DataFrame,
) -> tuple[pd.DataFrame, pd.DataFrame]:
    """Resample tasks and prior validation runs, never the held-out original run."""
    rng = np.random.default_rng(SEED + 1)
    draw_frames = []
    summaries = []
    for alias, agent in sample.groupby("alias", sort=True):
        task_costs = {
            "repeated_task_plugin": [],
            "repeated_task_lcb90": [],
        }
        human_costs = []
        for _, task in agent.groupby("task_id", sort=True):
            y = task["score_binarized"].to_numpy(dtype=float)
            c = task["generation_cost"].to_numpy(dtype=float)
            h = float(task["human_cost"].iloc[0])
            n = len(task)
            heldout_plugin = []
            heldout_lower = []
            for heldout in range(n):
                # Draw validation evidence only from *other original run IDs*.
                # A bootstrap duplicate of the evaluated run must not leak its
                # outcome/cost into the route chosen for that run.
                training = np.concatenate((np.arange(heldout), np.arange(heldout + 1, n)))
                drawn = training[rng.integers(0, n - 1, size=(BOOTSTRAPS, n - 1))]
                prior_y = y[drawn]
                prior_p = prior_y.mean(axis=1)
                prior_c = c[drawn].mean(axis=1)
                realized_saving = y[heldout] * h - c[heldout]
                plugin_route = optimal_route(prior_p, prior_c, h)
                heldout_plugin.append(h - plugin_route * realized_saving)
                lower_p = _success_lcb(prior_y.sum(axis=1), n - 1)
                lower_route = optimal_route(lower_p, prior_c, h)
                heldout_lower.append(h - lower_route * realized_saving)
            plugin_cost = np.mean(np.column_stack(heldout_plugin), axis=1)
            lower_cost = np.mean(np.column_stack(heldout_lower), axis=1)
            task_costs["repeated_task_plugin"].append(plugin_cost)
            task_costs["repeated_task_lcb90"].append(lower_cost)
            human_costs.append(h)

        human_array = np.asarray(human_costs)
        task_count = len(human_array)
        selected_tasks = rng.integers(
            0,
            task_count,
            size=(BOOTSTRAPS, task_count),
        )
        human_total = human_array[selected_tasks].sum(axis=1)
        alias_draws = {
            "bootstrap": np.arange(BOOTSTRAPS),
            "alias": alias,
        }
        draw_index = np.arange(BOOTSTRAPS)[:, None]
        for policy, costs in task_costs.items():
            cost_array = np.column_stack(costs)
            ratio = cost_array[draw_index, selected_tasks].sum(axis=1) / human_total
            alias_draws[policy] = ratio
            summaries.append(
                {
                    "alias": alias,
                    "policy": policy,
                    "low": float(np.quantile(ratio, 0.025)),
                    "high": float(np.quantile(ratio, 0.975)),
                }
            )
        draw_frames.append(pd.DataFrame(alias_draws))
    return pd.concat(draw_frames, ignore_index=True), pd.DataFrame(summaries)


def verification_frontier(sample: pd.DataFrame) -> pd.DataFrame:
    rows = []
    for share in np.linspace(0, 0.25, 51):
        cells = build_task_cells(sample, verification_share=float(share))
        summary = summarize_policies(cells)
        selected = summary[
            summary["weighting"].eq("equal_task_weight")
            & summary["policy"].isin(
                (
                    "perfect_outcome_information",
                    "human_benchmark_only",
                    "repeated_task_plugin",
                    "repeated_task_lcb90",
                )
            )
        ].copy()
        selected["verification_share"] = share
        rows.append(selected)
    return pd.concat(rows, ignore_index=True)


def joint_workflow_frontier(sample: pd.DataFrame) -> pd.DataFrame:
    """Reoptimize repeated-task routing over verification and salvage."""
    verification_grid = np.linspace(0, 0.3, 61)
    salvage_grid = np.linspace(0, 0.5, 51)
    rows = []
    for alias, agent in sample.groupby("alias", sort=True):
        policy_total = np.zeros(
            (len(verification_grid), len(salvage_grid)),
            dtype=float,
        )
        human_total = 0.0
        for _, task in agent.groupby("task_id", sort=True):
            y = task["score_binarized"].to_numpy(dtype=float)
            c = task["generation_cost"].to_numpy(dtype=float)
            h = float(task["human_cost"].iloc[0])
            n = len(task)
            prior_p = (y.sum() - y) / (n - 1)
            prior_c = (c.sum() - c) / (n - 1)
            expected_output_share = (
                prior_p[None, None, :]
                + (1 - prior_p[None, None, :])
                * salvage_grid[None, :, None]
            )
            expected_saving = (
                expected_output_share * h
                - prior_c[None, None, :]
                - verification_grid[:, None, None] * h
            )
            route = expected_saving >= 0
            realized_output_share = (
                y[None, None, :]
                + (1 - y[None, None, :])
                * salvage_grid[None, :, None]
            )
            realized_saving = (
                realized_output_share * h
                - c[None, None, :]
                - verification_grid[:, None, None] * h
            )
            policy_total += np.mean(
                h - route * realized_saving,
                axis=2,
            )
            human_total += h

        ratio = policy_total / human_total
        for q_index, verification_share in enumerate(verification_grid):
            for alpha_index, failed_work_salvage in enumerate(salvage_grid):
                rows.append(
                    {
                        "alias": alias,
                        "verification_share": verification_share,
                        "failed_work_salvage": failed_work_salvage,
                        "cost_ratio": ratio[q_index, alpha_index],
                        "saving_share": 1 - ratio[q_index, alpha_index],
                    }
                )
    return pd.DataFrame(rows)


def validation_depth_frontier(
    sample: pd.DataFrame,
    maximum_depth: int = 4,
) -> tuple[pd.DataFrame, pd.DataFrame]:
    """Evaluate finite validation samples and their recurrence payback."""
    depth_rows = []
    horizon_rows = []
    for alias, agent in sample.groupby("alias", sort=True):
        human_total = float(
            agent.groupby("task_id")["human_cost"].first().sum()
        )
        alias_depths = []
        for depth in range(1, maximum_depth + 1):
            task_rows = []
            for task_id, task in agent.groupby("task_id", sort=True):
                y = task["score_binarized"].to_numpy(dtype=float)
                c = task["generation_cost"].to_numpy(dtype=float)
                h = float(task["human_cost"].iloc[0])
                if len(task) <= depth:
                    raise RuntimeError(
                        f"{alias}/{task_id} cannot support depth {depth}"
                    )
                heldout_costs = []
                heldout_routes = []
                for heldout in range(len(task)):
                    training_pool = [
                        index
                        for index in range(len(task))
                        if index != heldout
                    ]
                    for training in combinations(training_pool, depth):
                        training_index = list(training)
                        route = bool(
                            optimal_route(
                                y[training_index].mean(),
                                c[training_index].mean(),
                                h,
                            )
                        )
                        realized_saving = float(
                            accepted_output_saving(
                                y[heldout],
                                c[heldout],
                                h,
                            )
                        )
                        heldout_costs.append(
                            h - route * realized_saving
                        )
                        heldout_routes.append(route)
                task_rows.append(
                    {
                        "human_cost": h,
                        "policy_cost": float(np.mean(heldout_costs)),
                        "route_share": float(np.mean(heldout_routes)),
                        "validation_cost": depth * float(c.mean()),
                    }
                )
            task_frame = pd.DataFrame(task_rows)
            policy_total = float(task_frame["policy_cost"].sum())
            validation_cost = float(task_frame["validation_cost"].sum())
            per_cycle_saving = human_total - policy_total
            break_even = (
                validation_cost / per_cycle_saving
                if per_cycle_saving > 0
                else np.inf
            )
            row = {
                "alias": alias,
                "validation_attempts_per_task": depth,
                "cost_ratio": policy_total / human_total,
                "gross_saving_share": per_cycle_saving / human_total,
                "route_share": float(task_frame["route_share"].mean()),
                "validation_cost": validation_cost,
                "break_even_future_cycles": break_even,
            }
            alias_depths.append(row)
            depth_rows.append(row)

        for future_cycles in range(1, 257):
            candidates = [
                {
                    "validation_attempts_per_task": 0,
                    "net_saving": 0.0,
                    "net_saving_share": 0.0,
                }
            ]
            for row in alias_depths:
                net_saving = (
                    future_cycles
                    * human_total
                    * row["gross_saving_share"]
                    - row["validation_cost"]
                )
                candidates.append(
                    {
                        "validation_attempts_per_task": row[
                            "validation_attempts_per_task"
                        ],
                        "net_saving": net_saving,
                        "net_saving_share": (
                            net_saving / (future_cycles * human_total)
                        ),
                    }
                )
            for candidate in candidates:
                horizon_rows.append(
                    {
                        "alias": alias,
                        "future_cycles": future_cycles,
                        **candidate,
                    }
                )
    return pd.DataFrame(depth_rows), pd.DataFrame(horizon_rows)


def make_policy_figure(
    summary: pd.DataFrame,
    intervals: pd.DataFrame,
) -> None:
    policies = (
        "source_success_contingent",
        "perfect_outcome_information",
        "deploy_all_then_fallback",
        "human_benchmark_only",
        "repeated_task_plugin",
        "repeated_task_lcb90",
    )
    aliases = list(summary["alias"].unique())
    fig, axes = plt.subplots(1, len(aliases), figsize=(12, 4.6), sharey=True)
    if len(aliases) == 1:
        axes = [axes]
    colors = ["#8b8f97", "#235789", "#c44536", "#d19a2a", "#2a9d8f", "#5e548e"]
    for ax, alias in zip(axes, aliases):
        point = summary[
            summary["alias"].eq(alias)
            & summary["weighting"].eq("equal_task_weight")
        ].set_index("policy")
        ci = intervals[intervals["alias"].eq(alias)].set_index("policy")
        values = np.array([point.loc[p, "cost_ratio"] for p in policies])
        lower = np.array([ci.loc[p, "low"] for p in policies])
        upper = np.array([ci.loc[p, "high"] for p in policies])
        x = np.arange(len(policies))
        ax.bar(x, values, color=colors, width=0.72)
        ax.errorbar(
            x,
            values,
            yerr=np.vstack((values - lower, upper - values)),
            fmt="none",
            ecolor="#1f2933",
            capsize=3,
            linewidth=1,
        )
        ax.axhline(1, color="#1f2933", linewidth=1, linestyle="--")
        ax.set_title(alias)
        ax.set_xticks(x)
        ax.set_xticklabels(
            [FIGURE_LABELS[p] for p in policies],
            rotation=38,
            ha="right",
            fontsize=8.5,
        )
        ax.grid(axis="y", alpha=0.2)
    axes[0].set_ylabel("Cost per accepted output\n(human-only cost = 1)")
    fig.suptitle("Capability, routing information, and accepted-output cost")
    fig.tight_layout()
    fig.savefig(OUT / "fig_policy_costs.pdf", bbox_inches="tight")
    fig.savefig(OUT / "fig_policy_costs.png", dpi=220, bbox_inches="tight")
    plt.close(fig)


def make_frontier_figure(frontier: pd.DataFrame) -> None:
    styles = {
        "perfect_outcome_information": ("Perfect outcome information", "#235789", "-"),
        "human_benchmark_only": ("Human-cost signal only", "#d19a2a", ":"),
        "repeated_task_plugin": ("Repeated-task validation", "#2a9d8f", "-"),
        "repeated_task_lcb90": ("Success-LCB routing", "#5e548e", "--"),
    }
    aliases = list(frontier["alias"].unique())
    fig, axes = plt.subplots(1, len(aliases), figsize=(11, 4), sharey=True)
    if len(aliases) == 1:
        axes = [axes]
    for ax, alias in zip(axes, aliases):
        subset = frontier[frontier["alias"].eq(alias)]
        for policy, (label, color, linestyle) in styles.items():
            line = subset[subset["policy"].eq(policy)]
            ax.plot(
                100 * line["verification_share"],
                100 * line["saving_share"],
                label=label,
                color=color,
                linestyle=linestyle,
                linewidth=2,
            )
        ax.axhline(0, color="#1f2933", linewidth=1)
        ax.set_title(alias)
        ax.set_xlabel("Verification and handoff cost\n(% of human benchmark)")
        ax.grid(alpha=0.2)
    axes[0].set_ylabel("Accepted-output saving (%)")
    axes[-1].legend(frameon=False, fontsize=8, loc="best")
    fig.tight_layout()
    fig.savefig(OUT / "fig_verification_frontier.pdf", bbox_inches="tight")
    fig.savefig(
        OUT / "fig_verification_frontier.png",
        dpi=220,
        bbox_inches="tight",
    )
    plt.close(fig)


def make_validation_figure(horizons: pd.DataFrame) -> None:
    aliases = list(horizons["alias"].unique())
    colors = {
        0: "#1f2933",
        1: "#d19a2a",
        2: "#2a9d8f",
        3: "#235789",
        4: "#5e548e",
    }
    fig, axes = plt.subplots(1, len(aliases), figsize=(10.8, 4), sharey=True)
    if len(aliases) == 1:
        axes = [axes]
    for ax, alias in zip(axes, aliases):
        group = horizons[horizons["alias"].eq(alias)]
        for depth, line in group.groupby("validation_attempts_per_task"):
            ax.plot(
                line["future_cycles"],
                100 * line["net_saving_share"],
                color=colors[int(depth)],
                linewidth=1.8,
                label=f"{int(depth)} validation runs/task",
            )
        ax.axhline(0, color="#1f2933", linewidth=0.8)
        ax.set_xscale("log", base=2)
        ax.set_xlim(1, 256)
        ax.set_xticks([1, 2, 4, 8, 16, 32, 64, 128, 256])
        ax.set_xticklabels(["1", "2", "4", "8", "16", "32", "64", "128", "256"])
        ax.set_title(alias)
        ax.set_xlabel("Future repetitions of the task portfolio")
        ax.grid(alpha=0.2)
    axes[0].set_ylabel("Net saving after validation\n(% of cumulative human cost)")
    axes[-1].legend(frameon=False, fontsize=7.5, loc="best")
    fig.suptitle("Routing information must be amortized")
    fig.tight_layout()
    fig.savefig(OUT / "fig_validation_frontier.pdf", bbox_inches="tight")
    fig.savefig(
        OUT / "fig_validation_frontier.png",
        dpi=220,
        bbox_inches="tight",
    )
    plt.close(fig)


def make_joint_workflow_figure(frontier: pd.DataFrame) -> None:
    aliases = list(frontier["alias"].unique())
    fig, axes = plt.subplots(1, len(aliases), figsize=(10.8, 4), sharey=True)
    if len(aliases) == 1:
        axes = [axes]
    image = None
    for ax, alias in zip(axes, aliases):
        group = frontier[frontier["alias"].eq(alias)]
        pivot = group.pivot(
            index="verification_share",
            columns="failed_work_salvage",
            values="saving_share",
        )
        image = ax.contourf(
            100 * pivot.columns.to_numpy(),
            100 * pivot.index.to_numpy(),
            100 * pivot.to_numpy(),
            levels=np.linspace(-1, 35, 19),
            cmap="RdYlBu",
            extend="both",
        )
        ax.set_title(alias)
        ax.set_xlabel("Failed-work salvage (% of human cost)")
    axes[0].set_ylabel("Verification and handoff\n(% of human cost)")
    colorbar = fig.colorbar(image, ax=axes, fraction=0.035, pad=0.03)
    colorbar.set_label("Reoptimized accepted-output saving (%)")
    fig.suptitle("Joint workflow uncertainty")
    fig.subplots_adjust(left=0.09, right=0.88, bottom=0.15, top=0.84, wspace=0.14)
    fig.savefig(OUT / "fig_joint_workflow_frontier.pdf", bbox_inches="tight")
    fig.savefig(
        OUT / "fig_joint_workflow_frontier.png",
        dpi=220,
        bbox_inches="tight",
    )
    plt.close(fig)


def make_routing_map(cells: pd.DataFrame) -> None:
    aliases = list(cells["alias"].unique())
    fig, axes = plt.subplots(1, len(aliases), figsize=(10.5, 4.2), sharex=True, sharey=True)
    if len(aliases) == 1:
        axes = [axes]
    for ax, alias in zip(axes, aliases):
        group = cells[cells["alias"].eq(alias)]
        scatter = ax.scatter(
            group["success_probability"],
            group["attempt_to_human_cost"],
            c=group["repeated_route_share"],
            cmap="viridis",
            vmin=0,
            vmax=1,
            s=24,
            alpha=0.8,
            edgecolor="none",
        )
        ax.plot([0, 1], [0, 1], color="#c44536", linestyle="--", linewidth=1.2)
        ax.set_title(alias)
        ax.set_xlabel("Observed task success rate")
        ax.set_xlim(-0.02, 1.02)
        ax.set_ylim(-0.02, 1.05)
        ax.grid(alpha=0.18)
    axes[0].set_ylabel("Attempt cost / human benchmark cost")
    colorbar = fig.colorbar(scatter, ax=axes, fraction=0.035, pad=0.03)
    colorbar.set_label("Share routed to AI in leave-one-run-out policy")
    fig.suptitle("The routing boundary is task-specific")
    fig.subplots_adjust(left=0.08, right=0.89, bottom=0.14, top=0.84, wspace=0.15)
    fig.savefig(OUT / "fig_routing_map.pdf", bbox_inches="tight")
    fig.savefig(OUT / "fig_routing_map.png", dpi=220, bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--runs", type=Path)
    args = parser.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)

    runs, digest, source_bytes = load_runs(args.runs)
    sample = analysis_sample(runs)
    cells = build_task_cells(sample)
    summary = summarize_policies(cells)
    draws, intervals = bootstrap_primary(cells)
    repeated_draws, repeated_intervals = bootstrap_repeated_policy(sample)
    if not sample.groupby(["alias", "task_id"])["human_score"].nunique().eq(1).all():
        raise AssertionError("human_score varies within an agent--task cell")
    lower_human_score_cells = sample[sample["human_score"].lt(1)][
        ["alias", "task_id"]
    ].drop_duplicates()
    human_score_sample = sample[sample["human_score"].ge(1)].copy()
    human_score_cells = build_task_cells(human_score_sample)
    human_score_summary = summarize_policies(human_score_cells)
    human_score_summary = human_score_summary[
        human_score_summary["weighting"].eq("equal_task_weight")
    ].copy()
    human_score_summary["sample"] = "human_score_ge_1"
    human_score_summary["tasks"] = human_score_summary["alias"].map(
        human_score_cells.groupby("alias")["task_id"].nunique()
    )
    human_score_summary["excluded_cells"] = human_score_summary["alias"].map(
        lower_human_score_cells.groupby("alias")["task_id"].nunique()
    )
    frontier = verification_frontier(sample)
    joint_frontier = joint_workflow_frontier(sample)
    validation_depths, validation_horizons = validation_depth_frontier(sample)

    cells.to_csv(OUT / "task_policy_cells.csv", index=False)
    summary.to_csv(OUT / "policy_summary.csv", index=False)
    draws.to_csv(OUT / "policy_bootstrap.csv", index=False)
    intervals.to_csv(OUT / "policy_bootstrap_summary.csv", index=False)
    repeated_draws.to_csv(
        OUT / "repeated_policy_two_stage_bootstrap.csv",
        index=False,
    )
    repeated_intervals.to_csv(
        OUT / "repeated_policy_two_stage_bootstrap_summary.csv",
        index=False,
    )
    human_score_summary.to_csv(OUT / "human_score_sensitivity.csv", index=False)
    frontier.to_csv(OUT / "verification_frontier.csv", index=False)
    joint_frontier.to_csv(OUT / "joint_workflow_frontier.csv", index=False)
    validation_depths.to_csv(OUT / "validation_depths.csv", index=False)
    validation_horizons.to_csv(OUT / "validation_horizons.csv", index=False)

    primary = summary[
        summary["weighting"].eq("equal_task_weight")
    ].pivot(index="alias", columns="policy", values="cost_ratio")
    realization = {}
    for alias, row in primary.iterrows():
        oracle_saving = 1 - row["perfect_outcome_information"]
        realization[alias] = {
            "human_benchmark_only": (
                (1 - row["human_benchmark_only"]) / oracle_saving
            ),
            "repeated_task_plugin": (
                (1 - row["repeated_task_plugin"]) / oracle_saving
            ),
        }
    verdict = {
        "source_url": URL,
        "source_commit": COMMIT,
        "source_sha256": digest,
        "source_bytes": source_bytes,
        "source_rows": len(runs),
        "analysis_rows": len(sample),
        "analysis_tasks": sample.groupby("alias")["task_id"].nunique().to_dict(),
        "cost_ratios": primary.to_dict(orient="index"),
        "oracle_saving_realization": realization,
        "validation_depths": validation_depths.replace(
            {np.inf: None}
        ).to_dict(orient="records"),
    }
    (OUT / "verdict.json").write_text(json.dumps(verdict, indent=2) + "\n")

    # Figure 1 is the primary task-cluster estimand; keep the sensitivity
    # intervals in their separate machine-readable table.
    make_policy_figure(summary, intervals)
    make_frontier_figure(frontier)
    make_joint_workflow_figure(joint_frontier)
    make_validation_figure(validation_horizons)
    make_routing_map(cells)
    print(json.dumps(verdict, indent=2))


if __name__ == "__main__":
    main()
