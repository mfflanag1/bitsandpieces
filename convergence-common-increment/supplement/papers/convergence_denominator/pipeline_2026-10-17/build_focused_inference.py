#!/usr/bin/env python3
"""Reproduce successor mean-increment and 12-country KLEMS intervals."""

from __future__ import annotations

from pathlib import Path
import sys

import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from src.convergence_denominator import decompose_endpoints  # noqa: E402

PAPER = ROOT / "output/convergence_denominator_paper"
KLEMS = ROOT / "output/convergence_denominator_klems"
OUT = Path(__file__).resolve().parent


def main() -> None:
    increments = []
    primary = pd.read_csv(PAPER / "primary_nonoverlapping_windows.csv")
    for row in primary.itertuples(index=False):
        name = row.dataset.lower().replace(" ", "_")
        path = PAPER / f"bootstrap_{name}_{row.start_year}_{row.end_year}.csv"
        draws = pd.read_csv(path)["mean_absolute_increment"].dropna()
        if len(draws) != 1999:
            raise AssertionError(f"Unexpected draw count: {path}")
        increments.append({"dataset": row.dataset, "start_year": row.start_year,
                           "end_year": row.end_year, "mean_absolute_increment": row.mean_absolute_increment,
                           "p025": draws.quantile(.025), "p975": draws.quantile(.975)})
    pd.DataFrame(increments).to_csv(OUT / "mean_increment_intervals.csv", index=False)

    rng = np.random.default_rng(261017)
    residuals = []
    for sector in ["TOT", "MARKT"]:
        path = KLEMS / f"countries_1999_2019_{sector}.csv"
        frame = pd.read_csv(path)[["country", "initial_level", "final_level"]]
        values = []
        for draw in range(1999):
            sample = frame.iloc[rng.integers(0, len(frame), len(frame))].copy()
            sample["country"] = [f"draw_{i}" for i in range(len(sample))]
            try:
                _, stats = decompose_endpoints(sample, years=20)
            except (ValueError, np.linalg.LinAlgError):
                continue
            values.append(stats["residual_beta"])
        if len(values) < 1900:
            raise AssertionError(f"Too few valid {sector} draws: {len(values)}")
        _, point = decompose_endpoints(frame, years=20)
        residuals.append({"sector": sector, "countries": len(frame), "draws": len(values),
                          "residual_beta": point["residual_beta"],
                          "p025": np.quantile(values, .025), "p975": np.quantile(values, .975)})
    residual_frame = pd.DataFrame(residuals).set_index("sector")
    residual_frame.reset_index().to_csv(OUT / "klems_residual_intervals.csv", index=False)
    gate = pd.read_csv(KLEMS / "focal_gate.csv").set_index("sector")
    sectors = ("TOT", "MARKT")
    if not set(sectors).issubset(gate.index) or not set(sectors).issubset(residual_frame.index):
        raise AssertionError("Both KLEMS sectors are required for the manuscript table")
    for sector in sectors:
        expected = gate.loc[sector, "klems_actual_beta"] - gate.loc[sector, "klems_denominator_beta"]
        if abs(expected - residual_frame.loc[sector, "residual_beta"]) > 1e-10:
            raise AssertionError(f"KLEMS residual identity failed for {sector}")

    def gate_row(label: str, key: str, spec: str = ".4f") -> str:
        values = " & ".join(format(gate.loc[s, key], spec) for s in sectors)
        return f"{label} & {values} \\\\"

    lines = [
        r"\begin{table}[H]",
        r"\centering",
        r"\caption{Growth-architecture replication: EU KLEMS TFP growth with identical",
        r"PWT level anchors, matched-sample 1999--2019 window.}",
        r"\label{tab:klems_replication}",
        r"\begin{tabular}{lcc}",
        r"\toprule",
        r" & Total economy & Market economy \\",
        r"\midrule",
        gate_row("Countries", "countries", "d"),
        gate_row(r"Actual $\beta$, KLEMS growth", "klems_actual_beta"),
        gate_row(r"Actual $\beta$, PWT growth (matched)", "pwt_actual_beta"),
        gate_row(r"Denominator $\beta$, KLEMS", "klems_denominator_beta"),
        gate_row(r"Denominator $\beta$, PWT (matched)", "pwt_denominator_beta"),
        "Residual $\\beta$, KLEMS & "
        + " & ".join(format(residual_frame.loc[s, "residual_beta"], ".4f") for s in sectors)
        + r" \\",
        r"KLEMS residual bootstrap 95\% interval & "
        + " & ".join(
            f"[{residual_frame.loc[s, 'p025']:.4f}, {residual_frame.loc[s, 'p975']:.4f}]"
            for s in sectors
        )
        + r" \\",
        gate_row("Denominator share, KLEMS", "klems_denominator_share", ".3f"),
        gate_row("Denominator share, PWT (matched)", "pwt_denominator_share", ".3f"),
        r"PWT bootstrap 95\% share interval & "
        + " & ".join(
            f"[{gate.loc[s, 'pwt_share_p025']:.3f}, {gate.loc[s, 'pwt_share_p975']:.3f}]"
            for s in sectors
        )
        + r" \\",
        r"\bottomrule",
        r"\end{tabular}",
        r"\end{table}",
    ]
    table = ROOT / "papers/convergence_denominator/tables/klems_replication.tex"
    table.write_text("\n".join(lines) + "\n")
    print("Reproduced nine primary-increment intervals and two KLEMS residual intervals")


if __name__ == "__main__":
    main()
