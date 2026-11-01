"""Check three manuscript tables against the shipped machine-readable results."""

from __future__ import annotations

import json
from pathlib import Path

import pandas as pd

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "papers/convergence_denominator"
OUT = ROOT / "output/convergence_denominator_paper"


def _rows(table: Path) -> list[list[str]]:
    lines = table.read_text().splitlines()
    body = lines[lines.index(r"\midrule") + 1 : lines.index(r"\bottomrule")]
    return [[c.strip() for c in line.rstrip("\\ ").split("&")] for line in body]


def test_table2_matches_intervals_and_bootstrap_draws() -> None:
    """Table 2 was typed from mean_increment_intervals.csv; check it and the CSV's sources."""
    csv = pd.read_csv(PAPER / "pipeline_2026-10-17/mean_increment_intervals.csv")
    rows = _rows(PAPER / "tables/mean_increment_inference.tex")
    assert len(rows) == len(csv) == 9
    for cells, rec in zip(rows, csv.itertuples(index=False)):
        name = rec.dataset.lower().replace(" ", "_")
        draws = pd.read_csv(OUT / f"bootstrap_{name}_{rec.start_year}_{rec.end_year}.csv")
        draws = draws["mean_absolute_increment"].dropna()
        assert len(draws) == 1999
        assert abs(draws.quantile(0.025) - rec.p025) < 1e-12
        assert abs(draws.quantile(0.975) - rec.p975) < 1e-12
        assert cells[1] == f"{rec.start_year}--{rec.end_year}"
        assert cells[2] == f"{rec.mean_absolute_increment:.4f}"
        assert cells[3] == f"[{rec.p025:.4f}, {rec.p975:.4f}]"


def test_appendix_horizon_table_matches_horizon_summary() -> None:
    summary = pd.read_csv(OUT / "horizon_summary.csv")
    rows = _rows(PAPER / "tables/horizon_robustness.tex")
    names = {"BCL PPP": "BCL PPP TFP", "PWT production": "PWT production TFP", "PWT welfare": "PWT welfare TFP"}
    assert len(rows) == 3
    for cells in rows:
        part = summary[summary.dataset.eq(names[cells[0]])].sort_values("horizon")
        assert part.horizon.tolist() == [10, 15, 20, 25, 30]
        assert cells[1:] == [f"{v:.2f}" for v in part.median_denominator_share]


def test_application_conventional_interval_keeps_its_sign() -> None:
    data = json.loads((PAPER / "pipeline_2026-10-31/pwt_blog_application/reproduction_and_decomposition.json").read_text())
    upper = data["bootstrap"]["all_103"]["conventional"]["p975"]
    assert upper < 0
    line = next(l for l in (PAPER / "tables/pwt_blog_application.tex").read_text().splitlines() if "= Panel A" in l)
    assert line.split("&")[-1].strip().rstrip("\\ ").endswith(f"{100 * upper:+.2f}]")
