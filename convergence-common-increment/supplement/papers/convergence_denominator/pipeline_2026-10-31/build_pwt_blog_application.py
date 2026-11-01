#!/usr/bin/env python3
"""Apply the common-increment decomposition to the PWT team's 1990-2019 convergence illustration.

Source exercise: Marapin, Inklaar and Gouma, "Global Comparisons of Income and Productivity: The Penn
World Table", The Productivity Institute, 11 July 2023 (CC BY), interactive chart
https://www.productivity.ac.uk/ProductivityLab/20230710_PWT_GA.html built on PWT 10.01.
Panel (a): average annual log growth of GDP per hour, 1990-2019, against GDP per hour in 1990
(2017 US dollars, log-2 scale); panels (b)-(d) split growth into capital-per-output, human-capital
and TFP contributions, and the slopes add up. The chart's embedded data (103 countries, x, y and the
three contributions) are read from ``pwt_blog_application/tpi_pwt_ga_chart_data.csv``.

This script (i) reproduces their four slopes from their data, (ii) checks their level variable against
PWT 10.01 ``cgdpo/(emp*avh)`` and their human-capital contribution against ``hc``, and (iii) applies
the common-increment decomposition to panel (a) with their regressor (log2 of initial GDP per hour),
with a 1,999-draw country bootstrap. Their input accounting is left untouched.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys

import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from src.convergence_denominator import decompose_endpoints  # noqa: E402

HERE = Path(__file__).resolve().parent
DATA = HERE / "pwt_blog_application/tpi_pwt_ga_chart_data.csv"
PWT1001_SHA = "bf2b66c5fd8b465870eeab8bbfa3a57e73253a3236a933286259efbbb5fb67a2"
T = 29  # 1990-2019
PANELS = {0: "GDP per hour", 2: "Capital per unit of output", 4: "Human capital", 6: "TFP (residual)"}


def slope_log2(y: np.ndarray, x: np.ndarray) -> tuple[float, float]:
    """OLS slope of y on log2(x) with HC1 standard error."""
    design = np.column_stack([np.ones(len(x)), np.log2(x)])
    inv = np.linalg.inv(design.T @ design)
    coef = inv @ design.T @ y
    resid = y - design @ coef
    meat = design.T @ (design * resid[:, None] ** 2)
    cov = inv @ meat @ inv * len(y) / (len(y) - 2)
    return float(coef[1]), float(np.sqrt(cov[1, 1]))


def decomposition(frame: pd.DataFrame) -> dict:
    """Common-increment split of panel (a) using the chart's own x (level) and y (growth)."""
    endpoints = pd.DataFrame({"country": frame.index, "initial_level": frame.x.to_numpy(),
                              "final_level": (frame.x * np.exp(T * frame.y)).to_numpy()})
    sample, stats = decompose_endpoints(endpoints, years=T)
    sample = sample.set_index("country")
    x = sample.initial_level.to_numpy()
    out = {"countries": len(sample), "mean_increment_usd_per_hour_per_year": stats["mean_absolute_increment"]}
    for key, col in [("conventional", "actual_log_growth"), ("denominator", "denominator_log_growth"), ("residual", "residual_log_growth")]:
        b, se = slope_log2(sample[col].to_numpy(), x)
        out[f"{key}_slope_per_doubling"] = b
        out[f"{key}_hc1_se"] = se
    if abs(out["conventional_slope_per_doubling"] - out["denominator_slope_per_doubling"] - out["residual_slope_per_doubling"]) > 1e-12:
        raise AssertionError("Slope identity failed")
    out["denominator_share"] = out["denominator_slope_per_doubling"] / out["conventional_slope_per_doubling"]
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pwt1001", type=Path, required=True)
    parser.add_argument("--draws", type=int, default=1999)
    parser.add_argument("--table-dir", type=Path, default=ROOT / "papers/convergence_denominator/tables")
    args = parser.parse_args()
    if hashlib.sha256(args.pwt1001.read_bytes()).hexdigest() != PWT1001_SHA:
        raise ValueError("PWT 10.01 workbook hash mismatch")

    raw = pd.read_csv(DATA)
    panels = {t: raw[raw.trace.eq(t)].set_index("code").sort_index() for t in PANELS}
    base = panels[0]
    if len(base) != 103:
        raise AssertionError(f"Expected 103 countries in the chart data; got {len(base)}")

    # (i) Reproduce the published slopes from the chart's own data.
    reproduced = {PANELS[t]: slope_log2(panels[t].y.to_numpy(), panels[t].x.to_numpy()) for t in PANELS}
    add_up = sum(reproduced[PANELS[t]][0] for t in (2, 4, 6)) - reproduced[PANELS[0]][0]

    # (ii) Variable checks against PWT 10.01.
    pwt = pd.read_excel(args.pwt1001, sheet_name="Data")[["countrycode", "year", "cgdpo", "rgdpna", "emp", "avh", "hc"]]
    y0 = pwt[pwt.year.eq(1990)].set_index("countrycode").reindex(base.index)
    y1 = pwt[pwt.year.eq(2019)].set_index("countrycode").reindex(base.index)
    level_pwt = y0.cgdpo / (y0.emp * y0.avh)
    has_hours = level_pwt.notna()
    implied_hours = (y0.cgdpo / y0.emp) / base.x
    hc_contrib = (np.log(y1.hc) - np.log(y0.hc)) / T
    growth_hours = (np.log(y1.rgdpna / (y1.emp * y1.avh)) - np.log(y0.rgdpna / (y0.emp * y0.avh))) / T
    checks = {
        "countries_with_avh_1990": int(has_hours.sum()),
        "level_max_rel_diff_where_avh": float(((level_pwt - base.x) / base.x)[has_hours].abs().max()),
        "imputed_hours_modal_value": float(implied_hours[~has_hours].round(1).mode().iloc[0]),
        "imputed_hours_share_at_modal_value": float((implied_hours[~has_hours].round(1) == implied_hours[~has_hours].round(1).mode().iloc[0]).mean()),
        "human_capital_contribution_max_abs_diff": float((hc_contrib - panels[4].y).abs().max()),
        "growth_max_abs_diff_where_avh": float((growth_hours - base.y)[growth_hours.notna()].abs().max()),
        "tfp_panel_equals_a_minus_b_minus_c_max_abs_diff": float((base.y - panels[2].y - panels[4].y - panels[6].y).abs().max()),
        "published_slopes_add_up_max_abs_diff": abs(add_up),
    }

    # (iii) Common-increment decomposition of panel (a), full sample and hours-observed subsample.
    results = {"all_103": decomposition(base), "avh_observed": decomposition(base[has_hours])}
    rng = np.random.default_rng(261101)
    boot = {}
    for name, frame in [("all_103", base), ("avh_observed", base[has_hours])]:
        draws = {"conventional": [], "denominator": [], "residual": [], "share": []}
        n = len(frame)
        for _ in range(args.draws):
            idx = rng.integers(0, n, n)
            sample = frame.iloc[idx].copy()
            sample.index = [f"d{j}" for j in range(n)]
            try:
                d = decomposition(sample)
            except (ValueError, np.linalg.LinAlgError):
                continue
            for k in ["conventional", "denominator", "residual"]:
                draws[k].append(d[f"{k}_slope_per_doubling"])
            draws["share"].append(d["denominator_share"] if d["conventional_slope_per_doubling"] < 0 else np.nan)
        boot[name] = {k: {"p025": float(np.nanquantile(v, .025)), "p975": float(np.nanquantile(v, .975)),
                          "successful_draws": int(np.sum(~np.isnan(v)))} for k, v in draws.items()}
        boot[name]["prob_share_ge_half"] = float(np.nanmean(np.asarray(draws["share"]) >= 0.5))
        boot[name]["prob_residual_negative"] = float(np.mean(np.asarray(draws["residual"]) < 0))

    out = HERE / "pwt_blog_application"
    (out / "reproduction_and_decomposition.json").write_text(json.dumps(
        {"published_slopes_reproduced_per_doubling": {k: {"slope": v[0], "hc1_se": v[1]} for k, v in reproduced.items()},
         "variable_checks": checks, "decomposition": results, "bootstrap": boot, "draws": args.draws}, indent=2) + "\n")

    r = results["all_103"]; b = boot["all_103"]; rs = results["avh_observed"]; bs = boot["avh_observed"]
    f = lambda v: f"{100*v:+.2f}"
    lines = [r"\begin{tabular}{lrrr}", r"\toprule",
             r"Slope per doubling of 1990 GDP per hour (pp per year) & Published & Reproduced & 95\% interval \\", r"\midrule",
             r"\multicolumn{4}{l}{\textit{Panel A. The PWT team's input accounting (their decomposition)}} \\"]
    for t in PANELS:
        name = PANELS[t]; s = reproduced[name][0]
        pub = {"GDP per hour": -0.21, "Capital per unit of output": 0.26, "Human capital": -0.07, "TFP (residual)": -0.40}[name]
        lines.append(f"\\quad {name} & {pub:+.2f} & {f(s)} & \\\\")
    lines += [r"\addlinespace", r"\multicolumn{4}{l}{\textit{Panel B. Common-increment split of the same GDP-per-hour slope (this paper)}} \\",
              f"\\quad Conventional $\\hat\\beta$ (= Panel A, GDP per hour) & -0.21 & {f(r['conventional_slope_per_doubling'])} & [{f(b['conventional']['p025'])}, {f(b['conventional']['p975'])}] \\\\",
              f"\\quad Denominator $\\hat\\beta^D$ (increment {r['mean_increment_usd_per_hour_per_year']:.2f} USD/hour/year) & & {f(r['denominator_slope_per_doubling'])} & [{f(b['denominator']['p025'])}, {f(b['denominator']['p975'])}] \\\\",
              f"\\quad Residual $\\hat\\beta^R$ & & {f(r['residual_slope_per_doubling'])} & [{f(b['residual']['p025'])}, {f(b['residual']['p975'])}] \\\\",
              f"\\quad Denominator share of conventional slope & & {r['denominator_share']:.2f} & [{b['share']['p025']:.2f}, {b['share']['p975']:.2f}] \\\\",
              r"\addlinespace", r"\multicolumn{4}{l}{\textit{Panel C. Same split, countries with observed 1990 hours only (" + f"{rs['countries']}" + r" countries)}} \\",
              f"\\quad Conventional $\\hat\\beta$ & & {f(rs['conventional_slope_per_doubling'])} & [{f(bs['conventional']['p025'])}, {f(bs['conventional']['p975'])}] \\\\",
              f"\\quad Denominator $\\hat\\beta^D$ & & {f(rs['denominator_slope_per_doubling'])} & [{f(bs['denominator']['p025'])}, {f(bs['denominator']['p975'])}] \\\\",
              f"\\quad Residual $\\hat\\beta^R$ & & {f(rs['residual_slope_per_doubling'])} & [{f(bs['residual']['p025'])}, {f(bs['residual']['p975'])}] \\\\",
              r"\bottomrule", r"\end{tabular}"]
    args.table_dir.mkdir(parents=True, exist_ok=True)
    (args.table_dir / "pwt_blog_application.tex").write_text("\n".join(lines) + "\n")
    print(json.dumps({"reproduced": {k: round(v[0]*100, 3) for k, v in reproduced.items()}, "checks": checks}, indent=1))
    print(json.dumps({"all_103": {k: (round(v, 5) if isinstance(v, float) else v) for k, v in r.items()},
                      "avh_observed": {k: (round(v, 5) if isinstance(v, float) else v) for k, v in rs.items()},
                      "boot_all": b, "boot_avh": bs}, indent=1))


if __name__ == "__main__":
    main()
