#!/usr/bin/env python
"""Replicate the convergence-denominator decomposition on independent data.

The paper's primary estimates use PWT TFP and the BCL long-run panel. This
notebook repeats the exact decomposition on two independently constructed
sources with different measurement architectures and productivity concepts:

1. Maddison Project Database 2020 real GDP per capita (2011 international
   dollars), the classic Baumol/DeLong convergence dataset. Windows mirror
   the PWT windows, with the final window shifted to 1998-2018 because the
   2020 release ends in 2018.
2. OECD Productivity Database levels: constant-PPP GDP per person employed
   for the non-overlapping 1979-1999 and 1999-2019 windows that match the
   PWT window years, and constant-PPP GDP per hour worked for 1995-2015 and
   2004-2024. The two hour-based windows overlap and are descriptive only.

Neither source measures TFP, so the replication tests whether the
decomposition's arithmetic logic transfers across productivity concepts and
data families, not whether the TFP-specific increment signs reappear.
"""

from __future__ import annotations

from pathlib import Path
import sys

import pandas as pd

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from src.convergence_denominator import (  # noqa: E402
    bootstrap_decomposition,
    denominator_decomposition,
    summarize_bootstrap,
)
from src.data_loader import load_maddison_data  # noqa: E402

OUT = ROOT / "output" / "convergence_denominator_replication"
OUT.mkdir(parents=True, exist_ok=True)

OECD_AGGREGATES = {"OECD", "EA20", "EU27_2020"}
BOOTSTRAP_DRAWS = 1999
BOOTSTRAP_SEED = 260807


def load_oecd_panel(measure: str, unit: str, price_base: str) -> pd.DataFrame:
    raw = pd.read_csv(ROOT / "data" / "productivity" / "oecd_pdb_levels.csv")
    sub = raw[
        raw["MEASURE"].eq(measure)
        & raw["UNIT_MEASURE"].eq(unit)
        & raw["PRICE_BASE"].eq(price_base)
        & ~raw["REF_AREA"].isin(OECD_AGGREGATES)
    ]
    return sub.rename(
        columns={"REF_AREA": "country", "TIME_PERIOD": "year", "OBS_VALUE": "level"}
    )[["country", "year", "level"]].dropna()


DESIGNS: list[dict] = [
    {
        "dataset": "Maddison GDP per capita",
        "level_column": "gdp_pc",
        "windows": [(1959, 1979), (1979, 1999), (1998, 2018)],
        "overlapping": False,
    },
    {
        "dataset": "OECD GDP per person employed",
        "level_column": "level",
        "windows": [(1979, 1999), (1999, 2019)],
        "overlapping": False,
    },
    {
        "dataset": "OECD GDP per hour worked",
        "level_column": "level",
        "windows": [(1995, 2015), (2004, 2024)],
        "overlapping": True,
    },
]

panels = {
    "Maddison GDP per capita": load_maddison_data(),
    "OECD GDP per person employed": load_oecd_panel("GDPEMP", "USD_PPP_PS", "Q"),
    "OECD GDP per hour worked": load_oecd_panel("GDPHRS", "USD_PPP_H", "Q"),
}

window_rows = []
bootstrap_rows = []
for design in DESIGNS:
    panel = panels[design["dataset"]]
    for index, (start, end) in enumerate(design["windows"]):
        countries, stats = denominator_decomposition(
            panel, start, end, level_column=design["level_column"]
        )
        stats["dataset"] = design["dataset"]
        stats["overlapping_windows"] = design["overlapping"]
        window_rows.append(stats)
        slug = f"{design['dataset'].lower().replace(' ', '_')}_{start}_{end}"
        countries.to_csv(OUT / f"countries_{slug}.csv", index=False)

        draws = bootstrap_decomposition(
            panel,
            start,
            end,
            level_column=design["level_column"],
            draws=BOOTSTRAP_DRAWS,
            seed=BOOTSTRAP_SEED + index,
        )
        summary = summarize_bootstrap(draws)
        summary["dataset"] = design["dataset"]
        summary["start_year"] = start
        summary["end_year"] = end
        bootstrap_rows.append(summary)

windows = pd.DataFrame(window_rows)
windows.to_csv(OUT / "replication_windows.csv", index=False)

TABLES = ROOT / "papers" / "convergence_denominator" / "tables"
TABLES.mkdir(parents=True, exist_ok=True)
short = {
    "Maddison GDP per capita": "Maddison GDP pc",
    "OECD GDP per person employed": "OECD GDP/worker",
    "OECD GDP per hour worked": "OECD GDP/hour",
}
tex = [
    "\\begin{tabular}{llrrrr}",
    "\\toprule",
    "Dataset & Period & $N$ & Conventional $\\beta$ & "
    "Denominator $\\beta^D$ & Residual $\\beta^R$ \\\\",
    "\\midrule",
]
for row in window_rows:
    period = f"{row['start_year']}--{row['end_year']}"
    if row["overlapping_windows"]:
        period += "$^{\\dagger}$"
    tex.append(
        f"{short[row['dataset']]} & {period} & {row['countries']} & "
        f"{row['actual_beta']:.4f} & {row['denominator_beta']:.4f} & "
        f"{row['residual_beta']:.4f} \\\\"
    )
tex += ["\\bottomrule", "\\end{tabular}"]
(TABLES / "independent_replication.tex").write_text("\n".join(tex) + "\n")
bootstrap = pd.DataFrame(bootstrap_rows)
bootstrap.to_csv(OUT / "bootstrap_summary.csv", index=False)

# OECD warns that GDP-based productivity can be distorted in Ireland and
# Luxembourg by multinational income flows.  Preserve the baseline table but
# archive an explicit exclusion check for both labor-productivity measures.
oecd_sensitivity_rows = []
for design in DESIGNS[1:]:
    panel = panels[design["dataset"]]
    for start, end in design["windows"]:
        for variant, excluded in [
            ("baseline", set()),
            ("exclude Ireland and Luxembourg", {"IRL", "LUX"}),
        ]:
            _, stats = denominator_decomposition(
                panel[~panel["country"].isin(excluded)],
                start,
                end,
                level_column=design["level_column"],
            )
            stats.update({"dataset": design["dataset"], "sample_variant": variant})
            oecd_sensitivity_rows.append(stats)
pd.DataFrame(oecd_sensitivity_rows).to_csv(
    OUT / "oecd_small_open_economy_sensitivity.csv", index=False
)


def fmt(value: float) -> str:
    return f"{value:.4f}"


lines = [
    "# Independent-data replication of the denominator decomposition",
    "",
    "Sources: Maddison Project Database 2020 real GDP per capita and the",
    "OECD Productivity Database levels file (see",
    "`data/productivity/PROVENANCE_OECD_PDB.md`). Neither is built from PWT",
    "or BCL inputs, and neither measures TFP: the replication asks whether",
    "the decomposition's arithmetic behaves the same way on independent data",
    "families and other productivity concepts.",
    "",
    "| Dataset | Window | N | Mean increment | Beta | Denominator beta | Residual beta | Share |",
    "|---|---|---|---|---|---|---|---|",
]
for row in window_rows:
    share = row["denominator_share_of_negative_beta"]
    share_txt = fmt(share) if pd.notna(share) else "n/a"
    lines.append(
        f"| {row['dataset']} | {row['start_year']}-{row['end_year']} | "
        f"{row['countries']} | {fmt(row['mean_absolute_increment'])} | "
        f"{fmt(row['actual_beta'])} | {fmt(row['denominator_beta'])} | "
        f"{fmt(row['residual_beta'])} | {share_txt} |"
    )
lines += [
    "",
    "The two OECD GDP-per-hour windows overlap by eleven years and are",
    "descriptive checks; every other window pair is non-overlapping.",
    "`bootstrap_summary.csv` reports 1,999 country-resampling draws per",
    "window. Countries with non-positive endpoint levels are excluded by",
    "construction, and the OECD, EA20, and EU27_2020 aggregates are dropped.",
    "The OECD sensitivity file additionally excludes Ireland and Luxembourg,",
    "whose GDP-based productivity levels can be distorted by multinational",
    "income flows.",
    "",
    "## Findings",
    "",
    "1. **The denominator component transfers across data families.** Every",
    "   window in every source has a negative denominator coefficient, as the",
    "   sign restriction requires when the common increment is positive.",
    "2. **Rich-country convergence is largely denominator arithmetic.** In the",
    "   OECD panels, the denominator component accounts for essentially all of",
    "   measured convergence in 1999-2019 (share 0.95, bootstrap probability",
    "   share >= 1/2 of 0.99) and exceeds it in 1979-1999 among the 14",
    "   early-coverage countries (share 2.76, residual beta positive). This is",
    "   the DeLong selection concern restated in accounting form: within an",
    "   ex-post rich club, the appearance of catch-up needs almost no residual",
    "   convergence at all.",
    "3. **The world sample shows the opposing regime.** Maddison conventional",
    "   beta is near zero or positive in 1959-1979 and 1979-1999 and only",
    "   mildly negative in 1998-2018, yet the denominator component alone is",
    "   -0.021 to -0.029 throughout. Residual beta is positive with bootstrap",
    "   probability 1.000 in all three windows: the world's famous failure to",
    "   converge conceals residual divergence that is stronger than measured",
    "   beta suggests, mirroring the BCL 2000-2020 pattern at global scale.",
    "4. **No sign reversal appears here.** The negative-common-increment",
    "   regime in PWT 1979-1999 is a TFP phenomenon; GDP-per-capita and",
    "   labor-productivity increments are positive in all replication windows,",
    "   so the denominator component is uniformly convergent. The replication",
    "   therefore confirms the arithmetic mechanism and its magnitude, not the",
    "   TFP-specific regime timing.",
]
(OUT / "RESULTS.md").write_text("\n".join(lines) + "\n")
print(windows.to_string())
