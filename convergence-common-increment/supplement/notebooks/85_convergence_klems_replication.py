"""Replicate the convergence-denominator decomposition with EU KLEMS TFP growth.

The paper's PWT estimates anchor country levels to cross-country comparable
``ctfp`` at each window start and grow them with PWT ``rtfpna``.  This
replication keeps the identical anchor but replaces the growth path with the
EU KLEMS & INTANProd value-added TFP index (``VATFP_I``), an independently
constructed national-accounts growth-accounting architecture.  The sharpest
comparison is therefore matched-sample: the same countries and window,
decomposed once with KLEMS growth and once with PWT growth.

Locked gate (stated before execution): the replication supports the paper if,
in the matched 1999-2019 window, (i) actual beta and denominator beta agree in
sign between KLEMS and PWT, and (ii) the KLEMS denominator share lies inside
the matched-PWT country-bootstrap 95% interval.  KLEMS TFP exists only for
1995-2021 and mostly rich countries, so this tests measurement architecture,
not the paper's full country composition.
"""

from pathlib import Path
import sys

import pandas as pd

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from src.convergence_denominator import (
    bootstrap_decomposition,
    bridge_pwt_levels,
    denominator_decomposition,
    summarize_bootstrap,
)
from src.data_loader import load_penn_world_tables
from src.klems_convergence import build_anchored_panel, load_klems_tfp

OUT = ROOT / "output" / "convergence_denominator_klems"
OUT.mkdir(parents=True, exist_ok=True)

HORIZON = 20
STARTS = list(range(1995, 2002))
FOCAL_START, FOCAL_END = 1999, 2019
MINIMUM_COUNTRIES = 10

klems = load_klems_tfp()
pwt = load_penn_world_tables()

atlas_rows = []
focal_tables = {}
for sector in ("TOT", "MARKT"):
    for start in STARTS:
        end = start + HORIZON
        panel = build_anchored_panel(klems, pwt, sector, start)
        if panel.empty:
            continue
        bridged = bridge_pwt_levels(panel, start)
        try:
            countries, stats = denominator_decomposition(
                bridged, start, end, level_column="level"
            )
        except ValueError:
            continue
        if len(countries) < MINIMUM_COUNTRIES:
            continue
        stats.update({"sector": sector, "growth_source": "KLEMS"})
        atlas_rows.append(stats)
        if (start, end) == (FOCAL_START, FOCAL_END):
            focal_tables[sector] = countries

        # Matched-sample PWT comparison: identical countries and window,
        # PWT rtfpna growth path instead of the KLEMS index.
        sample = sorted(countries["country"])
        pwt_panel = pwt[pwt["country"].isin(sample)].copy()
        pwt_bridged = bridge_pwt_levels(pwt_panel, start)
        try:
            pwt_countries, pwt_stats = denominator_decomposition(
                pwt_bridged, start, end, level_column="level"
            )
        except ValueError:
            continue
        pwt_stats.update({"sector": sector, "growth_source": "PWT-matched"})
        atlas_rows.append(pwt_stats)
        if (start, end) == (FOCAL_START, FOCAL_END):
            focal_tables[f"{sector}_pwt"] = pwt_countries

atlas = pd.DataFrame(atlas_rows)
atlas.to_csv(OUT / "window_atlas.csv", index=False)
for name, table in focal_tables.items():
    table.to_csv(OUT / f"countries_{FOCAL_START}_{FOCAL_END}_{name}.csv", index=False)

# Focal-window gate evaluation on the TOT aggregate.
focal = {}
for sector in ("TOT", "MARKT"):
    k = atlas[
        atlas["sector"].eq(sector)
        & atlas["growth_source"].eq("KLEMS")
        & atlas["start_year"].eq(FOCAL_START)
    ]
    p = atlas[
        atlas["sector"].eq(sector)
        & atlas["growth_source"].eq("PWT-matched")
        & atlas["start_year"].eq(FOCAL_START)
    ]
    if k.empty or p.empty:
        continue
    k, p = k.iloc[0], p.iloc[0]

    sample = sorted(focal_tables[sector]["country"])
    pwt_bridged = bridge_pwt_levels(
        pwt[pwt["country"].isin(sample)].copy(), FOCAL_START
    )
    draws = bootstrap_decomposition(
        pwt_bridged, FOCAL_START, FOCAL_END, level_column="level"
    )
    boot = summarize_bootstrap(draws)

    sign_agreement = (
        k["actual_beta"] * p["actual_beta"] > 0
        and k["denominator_beta"] * p["denominator_beta"] > 0
    )
    share_in_interval = (
        boot["denominator_share_of_negative_beta_p025"]
        <= k["denominator_share_of_negative_beta"]
        <= boot["denominator_share_of_negative_beta_p975"]
    )
    focal[sector] = {
        "sector": sector,
        "countries": int(k["countries"]),
        "klems_actual_beta": k["actual_beta"],
        "pwt_actual_beta": p["actual_beta"],
        "klems_denominator_beta": k["denominator_beta"],
        "pwt_denominator_beta": p["denominator_beta"],
        "klems_denominator_share": k["denominator_share_of_negative_beta"],
        "pwt_denominator_share": p["denominator_share_of_negative_beta"],
        "pwt_share_p025": boot["denominator_share_of_negative_beta_p025"],
        "pwt_share_p975": boot["denominator_share_of_negative_beta_p975"],
        "sign_agreement": sign_agreement,
        "share_in_pwt_interval": share_in_interval,
        "gate_pass": bool(sign_agreement and share_in_interval),
    }

gate = pd.DataFrame(focal.values())
gate.to_csv(OUT / "focal_gate.csv", index=False)

tot = focal.get("TOT", {})
markt = focal.get("MARKT", {})


def _fmt(entry: dict, key: str, spec: str = ".4f") -> str:
    return format(entry[key], spec) if entry else "n/a"


verdict = (
    "PASS" if tot.get("gate_pass") else "FAIL"
) if tot else "NOT EVALUABLE"

(OUT / "RESULTS.md").write_text(f"""# EU KLEMS replication of the convergence denominator

## Locked gate

Stated before execution: in the matched {FOCAL_START}-{FOCAL_END} window the
KLEMS and PWT decompositions must (i) agree in sign on actual beta and
denominator beta and (ii) the KLEMS denominator share must lie inside the
matched-sample PWT country-bootstrap 95% interval.  Evaluated on the TOT
(total economy) aggregate; MARKT is a robustness companion.

## Verdict: {verdict}

| | TOT | MARKT |
|---|---|---|
| Countries | {tot.get('countries', 'n/a')} | {markt.get('countries', 'n/a')} |
| KLEMS actual beta | {_fmt(tot, 'klems_actual_beta')} | {_fmt(markt, 'klems_actual_beta')} |
| PWT actual beta (matched) | {_fmt(tot, 'pwt_actual_beta')} | {_fmt(markt, 'pwt_actual_beta')} |
| KLEMS denominator beta | {_fmt(tot, 'klems_denominator_beta')} | {_fmt(markt, 'klems_denominator_beta')} |
| PWT denominator beta (matched) | {_fmt(tot, 'pwt_denominator_beta')} | {_fmt(markt, 'pwt_denominator_beta')} |
| KLEMS denominator share | {_fmt(tot, 'klems_denominator_share', '.3f')} | {_fmt(markt, 'klems_denominator_share', '.3f')} |
| PWT denominator share (matched) | {_fmt(tot, 'pwt_denominator_share', '.3f')} | {_fmt(markt, 'pwt_denominator_share', '.3f')} |
| PWT bootstrap 95% share interval | [{_fmt(tot, 'pwt_share_p025', '.3f')}, {_fmt(tot, 'pwt_share_p975', '.3f')}] | [{_fmt(markt, 'pwt_share_p025', '.3f')}, {_fmt(markt, 'pwt_share_p975', '.3f')}] |
| Sign agreement | {tot.get('sign_agreement', 'n/a')} | {markt.get('sign_agreement', 'n/a')} |
| Share in PWT interval | {tot.get('share_in_pwt_interval', 'n/a')} | {markt.get('share_in_pwt_interval', 'n/a')} |

## Interpretation limits

- The anchor is still PWT `ctfp`; only the growth path is independent.  This
  is a growth-measurement-architecture replication, not an independent-levels
  replication.
- EU KLEMS covers 1995-2021 and mostly rich economies, so the country
  composition differs sharply from the paper's PWT and BCL samples; the
  matched-sample design controls for this within the comparison but the
  result does not speak to the paper's full-sample magnitudes.
- The full window atlas (rolling starts {STARTS[0]}-{STARTS[-1]}, both
  aggregates, KLEMS and matched-PWT rows) is in `window_atlas.csv`.
""")

snippet = f"""% Preliminary KLEMS table from focal_gate.csv.
% The successor manuscript table, including residual-bootstrap intervals,
% is generated by pipeline_2026-10-17/build_focused_inference.py.
\\begin{{table}}[H]
\\centering
\\caption{{Growth-architecture replication: EU KLEMS TFP growth with identical
PWT level anchors, matched-sample {FOCAL_START}--{FOCAL_END} window.}}
\\label{{tab:klems_replication}}
\\begin{{tabular}}{{lcc}}
\\toprule
 & Total economy & Market economy \\\\
\\midrule
Countries & {tot.get('countries', 'n/a')} & {markt.get('countries', 'n/a')} \\\\
Actual $\\beta$, KLEMS growth & {_fmt(tot, 'klems_actual_beta')} & {_fmt(markt, 'klems_actual_beta')} \\\\
Actual $\\beta$, PWT growth (matched) & {_fmt(tot, 'pwt_actual_beta')} & {_fmt(markt, 'pwt_actual_beta')} \\\\
Denominator $\\beta$, KLEMS & {_fmt(tot, 'klems_denominator_beta')} & {_fmt(markt, 'klems_denominator_beta')} \\\\
Denominator $\\beta$, PWT (matched) & {_fmt(tot, 'pwt_denominator_beta')} & {_fmt(markt, 'pwt_denominator_beta')} \\\\
Denominator share, KLEMS & {_fmt(tot, 'klems_denominator_share', '.3f')} & {_fmt(markt, 'klems_denominator_share', '.3f')} \\\\
Denominator share, PWT (matched) & {_fmt(tot, 'pwt_denominator_share', '.3f')} & {_fmt(markt, 'pwt_denominator_share', '.3f')} \\\\
PWT bootstrap 95\\% share interval & [{_fmt(tot, 'pwt_share_p025', '.3f')}, {_fmt(tot, 'pwt_share_p975', '.3f')}] & [{_fmt(markt, 'pwt_share_p025', '.3f')}, {_fmt(markt, 'pwt_share_p975', '.3f')}] \\\\
\\bottomrule
\\end{{tabular}}
\\end{{table}}
"""
(OUT / "paper_snippet.tex").write_text(snippet)

print(atlas[[
    "sector", "growth_source", "start_year", "end_year", "countries",
    "actual_beta", "denominator_beta", "denominator_share_of_negative_beta",
]].to_string(index=False))
print(gate.to_string(index=False))
