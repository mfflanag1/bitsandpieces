#!/usr/bin/env python3
"""Out-of-sample comparison of growth benchmarks on the paper's own samples and windows.

Question: does a common absolute increment describe cross-country productivity growth better than a
common proportional rate, out of sample? For every primary sample (BCL; PWT 10.0 production and
welfare TFP, expanding and fixed-60) and window, four predictors of annual log growth g_i are fitted
on all countries but one and evaluated on the held-out country (leave-one-country-out):

  P  common proportional growth:  g_hat_i = mean(g)                                   (1 parameter)
  A  common absolute increment:   g_hat_i = (1/T) log(1 + T*Delta_bar / A_i0)         (1 parameter)
  M  mixture:                     g_hat_i = (1/T) log(exp(g T) + T*Delta / A_i0)       (2 parameters, least squares)
  L  linear beta regression:      g_hat_i = a + b log A_i0                            (2 parameters)

Reported: root-mean-square LOO prediction error in percentage points per year, in-sample RMSE, the
share of countries for which A beats P in absolute error, and a paired t-statistic on the squared
errors of A minus P. Descriptive; no causal or structural claim. Draws no inference about any
country's growth law; see Jones, Lopez-Salido and Philippon (2026) for time-series tests.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import sys

import numpy as np
import pandas as pd
from scipy.optimize import least_squares

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from src.convergence_denominator import bridge_pwt_levels, common_country_sample, denominator_decomposition  # noqa: E402
from src.data_loader import load_bcl_data, load_penn_world_tables  # noqa: E402

HERE = Path(__file__).resolve().parent


def fit_predict(train: pd.DataFrame, test: pd.DataFrame, years: int) -> dict[str, np.ndarray]:
    """Fit the four predictors on ``train`` and predict ``test`` growth."""
    g = train.g.to_numpy(); a0 = train.A0.to_numpy(); aT = train.AT.to_numpy()
    t_a0 = test.A0.to_numpy()
    out = {}
    out["P"] = np.full(len(test), g.mean())
    delta_bar = float(((aT - a0) / years).mean())
    arg = 1 + years * delta_bar / t_a0
    out["A"] = np.where(arg > 0, np.log(np.where(arg > 0, arg, 1.0)) / years, np.nan)
    X = np.column_stack([np.ones(len(a0)), np.log(a0)])
    coef = np.linalg.lstsq(X, g, rcond=None)[0]
    out["L"] = coef[0] + coef[1] * np.log(t_a0)

    def resid(theta, a, y):
        gg, dd = theta
        inner = np.exp(gg * years) + years * dd / a
        return np.where(inner > 0, np.log(np.where(inner > 0, inner, 1e-12)) / years, 10.0) - y
    best = None
    for start in [(g.mean(), delta_bar / 2), (0.0, delta_bar), (g.mean(), 0.0)]:
        sol = least_squares(resid, x0=start, args=(a0, g), method="lm")
        if not sol.success:
            continue
        if best is None or sol.cost < best.cost:
            best = sol
    if best is None:
        raise RuntimeError("Mixture fit failed from every start")
    gg, dd = best.x
    inner = np.exp(gg * years) + years * dd / t_a0
    out["M"] = np.where(inner > 0, np.log(np.where(inner > 0, inner, 1.0)) / years, np.nan)
    out["M_params"] = np.array([gg, dd])
    return out


def evaluate(endpoints: pd.DataFrame, years: int) -> dict:
    frame = endpoints.rename(columns={"initial_level": "A0", "final_level": "AT"}).reset_index(drop=True)
    frame["g"] = np.log(frame.AT / frame.A0) / years
    n = len(frame)
    errors = {k: np.full(n, np.nan) for k in ["P", "A", "M", "L"]}
    for i in range(n):
        train = frame.drop(index=i); test = frame.iloc[[i]]
        pred = fit_predict(train, test, years)
        for k in errors:
            errors[k][i] = pred[k][0] - test.g.iloc[0]
    full = fit_predict(frame, frame, years)
    insample = {k: float(np.sqrt(np.nanmean((full[k] - frame.g.to_numpy()) ** 2))) for k in ["P", "A", "M", "L"]}
    res = {"countries": n}
    for k in errors:
        e = errors[k]
        res[f"loo_rmse_{k}"] = float(np.sqrt(np.nanmean(e ** 2)))
        res[f"loo_failed_{k}"] = int(np.isnan(e).sum())
        res[f"insample_rmse_{k}"] = insample[k]
    d = errors["A"] ** 2 - errors["P"] ** 2
    ok = ~np.isnan(d)
    res["share_A_beats_P"] = float((np.abs(errors["A"]) < np.abs(errors["P"]))[ok].mean())
    res["paired_t_sqerr_A_minus_P"] = float(d[ok].mean() / (d[ok].std(ddof=1) / np.sqrt(ok.sum()))) if ok.sum() > 2 else np.nan
    dm = errors["M"] ** 2 - errors["P"] ** 2; okm = ~np.isnan(dm)
    res["paired_t_sqerr_M_minus_P"] = float(dm[okm].mean() / (dm[okm].std(ddof=1) / np.sqrt(okm.sum()))) if okm.sum() > 2 else np.nan
    res["mixture_g"], res["mixture_delta"] = map(float, full["M_params"])
    res["best_loo"] = min(["P", "A", "M", "L"], key=lambda k: res[f"loo_rmse_{k}"])
    return res


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table-dir", type=Path, default=ROOT / "papers/convergence_denominator/tables")
    args = parser.parse_args()
    bcl = load_bcl_data(); pwt = load_penn_world_tables()
    specs = []
    for start, end in [(1960, 1980), (1980, 2000), (2000, 2020)]:
        sample, _ = denominator_decomposition(bcl, start, end, level_column="tfp")
        specs.append(("BCL PPP TFP", "fixed 23", start, end, sample))
    for label, ts, cs in [("PWT production", "tfp", "tfp_cross"), ("PWT welfare", "tfp_welfare", "tfp_welfare_cross")]:
        core = common_country_sample(pwt, [1959, 1979, 1999, 2019], columns=[ts, cs])
        for start, end in [(1959, 1979), (1979, 1999), (1999, 2019)]:
            bridged = bridge_pwt_levels(pwt, start, time_series_column=ts, cross_section_column=cs, output_column="level")
            sample, _ = denominator_decomposition(bridged, start, end, level_column="level")
            specs.append((label, "expanding", start, end, sample))
            if start != 1959:  # the first window already defines the 60-country core
                fixed, _ = denominator_decomposition(bridged[bridged.country.isin(core)], start, end, level_column="level")
                specs.append((label, "fixed 60", start, end, fixed))
    # The PWT team's 1990-2019 GDP-per-hour illustration (103 countries; chart data, see build_pwt_blog_application.py).
    chart = pd.read_csv(HERE / "pwt_blog_application/tpi_pwt_ga_chart_data.csv")
    panel_a = chart[chart.trace.eq(0)].set_index("code").sort_index()
    blog = pd.DataFrame({"country": panel_a.index, "initial_level": panel_a.x.to_numpy(),
                         "final_level": (panel_a.x * np.exp(29 * panel_a.y)).to_numpy()})
    specs.append(("PWT 10.01 GDP per hour", "all", 1990, 2019, blog))
    rows = []
    for label, group, start, end, sample in specs:
        r = evaluate(sample[["country", "initial_level", "final_level"]], end - start)
        r.update({"dataset": label, "sample": group, "start_year": start, "end_year": end})
        rows.append(r)
        print(label, group, start, end, {k: round(r[f"loo_rmse_{k}"] * 100, 3) for k in "PAML"}, "best", r["best_loo"],
              "A>P share", round(r["share_A_beats_P"], 2), "t(A-P)", round(r["paired_t_sqerr_A_minus_P"], 2))
    table = pd.DataFrame(rows)
    out = HERE / "benchmark_validation_output"; out.mkdir(exist_ok=True)
    table.to_csv(out / "loo_validation.csv", index=False)
    lines = [r"\begin{tabular}{llrrrrrrr}", r"\toprule",
             r"Dataset & Window & $N$ & Prop. & Abs. & Mixture & Linear & Best & $|e_A|<|e_P|$ \\", r"\midrule"]
    names = {"P": "Prop.", "A": "Abs.", "M": "Mixture", "L": "Linear"}
    for r in table.itertuples():
        lab = r.dataset if r.sample in ("fixed 23", "expanding", "all") else f"{r.dataset} (fixed 60)"
        lines.append(f"{lab} & {r.start_year}--{r.end_year} & {r.countries:d} & {100*r.loo_rmse_P:.2f} & {100*r.loo_rmse_A:.2f} & "
                     f"{100*r.loo_rmse_M:.2f} & {100*r.loo_rmse_L:.2f} & {names[r.best_loo]} & {r.share_A_beats_P:.2f} \\\\")
    lines += [r"\bottomrule", r"\end{tabular}"]
    args.table_dir.mkdir(parents=True, exist_ok=True)
    (args.table_dir / "benchmark_validation.tex").write_text("\n".join(lines) + "\n")
    print(f"Wrote {out/'loo_validation.csv'} and benchmark_validation.tex")


if __name__ == "__main__":
    main()
