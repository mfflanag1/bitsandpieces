"""Record-unit sensitivity of the same-task API-minus-consumer automation gap.

AEI counts Claude.ai *conversations* but first-party API *records*. If one unit of
API work can be split into several records, a record share is not a work share
(Missing Denominator, Proposition 1). Let rho be the relative splitting factor:

    rho = (API records per unit of automation-mode work / per unit of augmentation-mode work)
          / (the same ratio for consumer conversations).

Then odds(work share) = odds(record share) / rho on the API side (consumer held as the
work unit), so the work-unit API share is  w = a / (a + rho (1 - a)).  The gap for task j
vanishes exactly at rho_j* = odds(a_j) / odds(c_j), the task's API-vs-consumer odds ratio.
rho is not published by AEI and is not identified from the public aggregates; this
script reports break-even values only.

Inputs: the derived task tables produced by the deployment-context pipeline
(../deployment_context_gap/outputs/). Only externally weighted (wage-bill) and
equal-task estimands are used, because traffic-based weights would also move with rho.

Usage: python3 -I -B record_unit_bound.py
"""
import os

import numpy as np
import pandas as pd

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "deployment_context_gap", "outputs")
LO, HI = 0.05, 0.95  # registered platform-tilt overlap trim
RHOS = [1, 1.25, 1.5, 2, 3, 5, 10]


def work_share(a, rho):
    a = np.asarray(a, float)
    return a / (a + rho * (1 - a))


def wmean(x, w):
    ok = np.isfinite(x) & np.isfinite(w) & (w >= 0)
    return float(np.average(x[ok], weights=w[ok]))


def solve(f, target, lo=1.0, hi=1e4):
    """Smallest rho in [lo, hi] with f(rho) <= target (f decreasing in rho)."""
    if f(lo) <= target:
        return lo
    if f(hi) > target:
        return float("inf")
    for _ in range(200):
        mid = np.sqrt(lo * hi)
        lo, hi = (mid, hi) if f(mid) > target else (lo, mid)
    return hi


def odds_ratio(a, c):
    with np.errstate(divide="ignore", invalid="ignore"):
        return (a / (1 - a)) / (c / (1 - c))


def gap_block(label, t):
    t = t[t["platform_tilt"].between(LO, HI)].copy()
    a, c = t["auto_share_api"].to_numpy(float), t["auto_share_consumer"].to_numpy(float)
    wb = t["wage_bill_weight"].to_numpy(float)
    eq = np.ones(len(t))
    orj = odds_ratio(a, c)
    pos = a > c
    lines = [f"== {label}: overlap sample n={len(t)} tasks (wage-bill weight available for "
             f"{int(np.isfinite(wb).sum())})"]
    for name, w in (("wage-bill", wb), ("equal-task", eq)):
        g = lambda r: wmean(work_share(a, r) - c, w)  # noqa: E731
        row = "  ".join(f"rho={r:g}: {100 * g(r):5.1f}" for r in RHOS)
        lines.append(f"  {name:10s} work-unit gap (pts)  {row}")
        lines.append(f"  {name:10s} break-even rho: gap < 15 pts at rho >= {solve(g, 0.15):.2f}; "
                     f"gap = 0 at rho = {solve(g, 0.0):.2f}")
    fin = orj[pos & np.isfinite(orj)]
    lines.append(f"  task odds ratios (tasks with positive gap, n={int(pos.sum())}; "
                 f"{int((pos & ~np.isfinite(orj)).sum())} have API share 1, immune to splitting): "
                 f"q10 {np.quantile(fin, .1):.2f}, q25 {np.quantile(fin, .25):.2f}, "
                 f"median {np.median(fin):.2f}, q75 {np.quantile(fin, .75):.2f}")
    for r in (2, 3, 5):
        lines.append(f"    share of all overlap tasks whose gap survives rho={r}: "
                     f"{np.mean(orj > r):.3f}")
    return lines


def lp_block(t):
    lines = ["== Monthly artifact LP bound under record splitting (API automation share "
             "transformed; artifact shares and consumer levels held fixed)"]
    for month, m in t.groupby("date_start"):
        m = m[m["platform_tilt"].between(LO, HI)]
        a = m["auto_share_api"].to_numpy(float)
        up = m["artifact_lp_api_upper"].to_numpy(float)
        assert np.allclose(a - up, m["artifact_lp_context_residual_lower"])
        f = lambda r: float(np.mean(work_share(a, r) - up))  # noqa: E731
        row = "  ".join(f"rho={r:g}: {100 * f(r):5.1f}" for r in RHOS)
        above = "  ".join(f"rho={r:g}: {np.mean(work_share(a, r) - up > 1e-8):.2f}" for r in (1, 1.5, 2, 3))
        lines.append(f"  {month} n={len(m)}  mean residual above sharp set (pts)  {row}")
        lines.append(f"    share of tasks above their set  {above}")
        lines.append(f"    mean residual = 0 at rho = {solve(f, 0.0):.2f}")
    return lines


if __name__ == "__main__":
    legacy = pd.read_csv(os.path.join(OUT, "table_aei_legacy_task_gaps.csv"))
    monthly = pd.read_csv(os.path.join(OUT, "table_aei_monthly_task_gaps.csv"))
    art = pd.read_csv(os.path.join(OUT, "artifact_extension", "task_month_artifact_gaps.csv"))
    # sanity: rho = 1 reproduces the registered wage-bill estimates (43.6, 37.8, 37.7)
    out = gap_block("Nov 2025 legacy release", legacy)
    for month, m in monthly.groupby("date_start"):
        out += gap_block(f"{month} monthly release", m)
    out += lp_block(art)
    print("\n".join(out))
