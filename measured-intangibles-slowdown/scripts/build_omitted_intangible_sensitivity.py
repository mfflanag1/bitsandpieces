#!/usr/bin/env python3
"""Build a break-even sensitivity frontier for omitted intangible capital."""

from __future__ import annotations

import argparse
import csv
import json
from io import StringIO
from pathlib import Path
from typing import Any

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
INPUT = ROOT / "results/tables/omitted_intangible_scale_bound.csv"
SPECIFICATION_INPUT = ROOT / "results/tables/slowdown_specification_curve.csv"
FRONTIER_OUTPUT = ROOT / "results/tables/omitted_intangible_sensitivity_frontier.csv"
SCENARIO_OUTPUT = ROOT / "results/tables/omitted_intangible_sensitivity_scenarios.csv"
SUMMARY_OUTPUT = ROOT / "results/tables/omitted_intangible_sensitivity_summary.json"
FIGURE_OUTPUT = ROOT / "figures/omitted_intangible_sensitivity_frontier.png"
SPECIFICATION_FIGURE_OUTPUT = ROOT / "figures/intangible_share_specification_curve.png"
SHARE_MULTIPLES = (0.5, 1.0, 2.0, 4.0, 8.0, 16.0, 32.0)
DECELERATION_MULTIPLES = (0.5, 1.0, 2.0, 4.0)
SCENARIOS = (
    ("parity", 1.0, 1.0),
    ("twice_income_same_deceleration", 2.0, 1.0),
    ("fourfold_income_double_deceleration", 4.0, 2.0),
    ("eightfold_income_double_deceleration", 8.0, 2.0),
)


class SensitivityError(ValueError):
    """Raised when the locked accounting input is inconsistent."""


def _load_bound(path: Path = INPUT) -> list[dict[str, float]]:
    with path.open(encoding="utf-8", newline="") as handle:
        raw = list(csv.DictReader(handle))
    rows = [
        {
            "target": float(row["target_slowdown_coverage_pct"]),
            "slowdown": float(row["aggregate_slowdown_pp"]),
            "measured": float(row["measured_intangible_contribution_pp"]),
            "additional_multiple": float(row["additional_multiple_of_measured"]),
        }
        for row in raw
    ]
    if [row["target"] for row in rows] != [10.0, 25.0, 50.0, 100.0]:
        raise SensitivityError("expected the locked 10/25/50/100 percent targets")
    if len({round(row["slowdown"], 14) for row in rows}) != 1:
        raise SensitivityError("aggregate slowdown must be common across targets")
    if len({round(row["measured"], 14) for row in rows}) != 1:
        raise SensitivityError("measured contribution must be common across targets")
    if rows[0]["slowdown"] <= 0 or rows[0]["measured"] <= 0:
        raise SensitivityError("sensitivity model requires positive inputs")
    for row in rows:
        implied = (row["target"] / 100.0) * row["slowdown"] / row["measured"] - 1.0
        if abs(implied - row["additional_multiple"]) > 1e-10:
            raise SensitivityError("input additional multiple violates the accounting identity")
    return rows


def build_outputs(path: Path = INPUT) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[str, Any]]:
    rows = _load_bound(path)
    slowdown = rows[0]["slowdown"]
    measured = rows[0]["measured"]
    frontier = []
    for row in rows:
        for share_multiple in SHARE_MULTIPLES:
            frontier.append({
                "target_slowdown_coverage_pct": row["target"],
                "required_additional_contribution_multiple": row["additional_multiple"],
                "omitted_service_income_share_multiple": share_multiple,
                "required_relative_service_growth_deceleration": row["additional_multiple"] / share_multiple,
                "identity": "share_multiple * deceleration_multiple = required_additional_multiple",
                "claim_ceiling": "break_even_sensitivity_not_estimate",
            })
    scenarios = []
    for scenario_id, share_multiple, deceleration_multiple in SCENARIOS:
        omitted_multiple = share_multiple * deceleration_multiple
        total = measured * (1.0 + omitted_multiple)
        coverage = 100.0 * total / slowdown
        scenarios.append({
            "scenario_id": scenario_id,
            "omitted_service_income_share_multiple": share_multiple,
            "relative_service_growth_deceleration": deceleration_multiple,
            "implied_additional_contribution_multiple": omitted_multiple,
            "implied_total_intangible_contribution_pp": total,
            "implied_slowdown_coverage_pct": coverage,
            "covers_10_pct": coverage >= 10.0,
            "covers_25_pct": coverage >= 25.0,
            "covers_50_pct": coverage >= 50.0,
            "covers_100_pct": coverage >= 100.0,
            "status": "illustrative_factorization_not_calibrated",
        })
    break_even = []
    for row in rows:
        for deceleration in DECELERATION_MULTIPLES:
            break_even.append({
                "target_slowdown_coverage_pct": row["target"],
                "assumed_relative_service_growth_deceleration": deceleration,
                "required_omitted_service_income_share_multiple": row["additional_multiple"] / deceleration,
            })
    summary = {
        "schema_version": "1.0",
        "status": "economic_sensitivity_frontier_complete",
        "evidence_class": "growth_accounting_break_even_sensitivity",
        "causal_claim_authorized": False,
        "measured_intangible_contribution_pp": measured,
        "aggregate_slowdown_pp": slowdown,
        "measured_slowdown_coverage_pct": 100.0 * measured / slowdown,
        "model": {
            "equation": "c_total = c_measured * (1 + sigma * gamma)",
            "sigma": "omitted capital-service income share divided by measured intangible capital-service income share",
            "gamma": "omitted capital-service growth deceleration divided by measured intangible deceleration",
            "break_even_condition": "sigma * gamma equals the required additional multiple",
            "maintained_assumptions": [
                "the real-value-added slowdown denominator is held fixed",
                "omitted capital services add to the declared contribution account without renormalizing observed factor shares",
                "sigma summarizes the relevant period-average service-income-share ratio",
                "gamma summarizes the contribution-relevant service-growth deceleration ratio",
            ],
        },
        "break_even_by_deceleration": break_even,
        "interpretation": "Conditional on a fixed output boundary and additive contribution convention, the model does not estimate sigma or gamma. It exposes their joint burden and prevents a large missing stock from being conflated with a large slowdown contribution.",
        "strongest_limitation": "Capitalizing omitted investment can change measured value added, the slowdown denominator, factor shares, and the residual. Income shares, service prices, depreciation, gestation, and period-specific service-growth deceleration for omitted assets are also not observed.",
    }
    return frontier, scenarios, summary


def _csv_text(rows: list[dict[str, Any]]) -> str:
    stream = StringIO(newline="")
    writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return stream.getvalue()


def _plot(frontier: list[dict[str, Any]], path: Path) -> None:
    fig, ax = plt.subplots(figsize=(7.2, 4.8))
    for target in (10.0, 25.0, 50.0, 100.0):
        selected = [row for row in frontier if row["target_slowdown_coverage_pct"] == target]
        ax.plot(
            [row["omitted_service_income_share_multiple"] for row in selected],
            [row["required_relative_service_growth_deceleration"] for row in selected],
            marker="o", linewidth=1.8, label=f"{target:g}% of slowdown",
        )
    ax.axhline(1.0, color="#555555", linewidth=1.0, linestyle="--")
    ax.axvline(1.0, color="#555555", linewidth=1.0, linestyle="--")
    ax.set_xscale("log", base=2)
    ax.set_yscale("log", base=2)
    ax.set_xlabel("Omitted service-income share / measured intangible share")
    ax.set_ylabel("Required relative service-growth deceleration")
    ax.set_title("Break-even frontier for omitted-intangible explanations")
    ax.grid(True, which="both", alpha=0.25)
    ax.legend(frameon=False, fontsize=8)
    fig.tight_layout()
    path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(path, dpi=180, metadata={"Software": "productivity-dynamism deterministic build"})
    plt.close(fig)


def _plot_specification_curve(path: Path = SPECIFICATION_FIGURE_OUTPUT) -> None:
    with SPECIFICATION_INPUT.open(encoding="utf-8", newline="") as handle:
        rows = list(csv.DictReader(handle))
    if len(rows) != 48:
        raise SensitivityError("expected the locked 48-specification curve")
    values = sorted(float(row["capitalized_intangibles_share_pct"]) for row in rows)
    median = (values[23] + values[24]) / 2
    fig, ax = plt.subplots(figsize=(7.2, 4.2))
    ax.scatter(range(1, len(values) + 1), values, s=20, color="#2457A7")
    ax.axhline(median, color="#B33A3A", linewidth=1.5, label=f"Median: {median:.2f}%")
    ax.axhline(0, color="#555555", linewidth=0.8)
    ax.set_xlabel("Specification, ordered by estimated share")
    ax.set_ylabel("Measured-intangible share of slowdown (%)")
    ax.set_title("Measured-intangible result across 48 specifications")
    ax.grid(True, axis="y", alpha=0.25)
    ax.legend(frameon=False)
    fig.tight_layout()
    path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(path, dpi=180, metadata={"Software": "productivity-dynamism deterministic build"})
    plt.close(fig)


def build(*, check: bool = False) -> dict[str, Any]:
    frontier, scenarios, summary = build_outputs()
    rendered = {
        FRONTIER_OUTPUT: _csv_text(frontier),
        SCENARIO_OUTPUT: _csv_text(scenarios),
        SUMMARY_OUTPUT: json.dumps(summary, indent=2, sort_keys=True) + "\n",
    }
    if check:
        for path, expected in rendered.items():
            if not path.is_file() or path.read_text(encoding="utf-8") != expected:
                raise SensitivityError(f"stale sensitivity artifact: {path}")
        if not FIGURE_OUTPUT.is_file() or FIGURE_OUTPUT.stat().st_size < 10_000:
            raise SensitivityError("sensitivity figure is missing or implausibly small")
        if not SPECIFICATION_FIGURE_OUTPUT.is_file() or SPECIFICATION_FIGURE_OUTPUT.stat().st_size < 10_000:
            raise SensitivityError("specification-curve figure is missing or implausibly small")
    else:
        for path, value in rendered.items():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(value, encoding="utf-8")
        _plot(frontier, FIGURE_OUTPUT)
        _plot_specification_curve()
    return summary


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    print(json.dumps(build(check=args.check), sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
