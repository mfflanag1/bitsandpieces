#!/usr/bin/env python3
"""Independent reconstruction of Jones, Lopez-Salido & Philippon (2026), "Is Growth Additive?".

Written from the paper's equations alone (Sections 2.1-2.2, 3.1-3.2, 4.1-4.2, 5.2, 6.1,
Appendix B.1, Appendix C).  No other code in the repository was read or imported.

Model A (additive):   A_t = A_{t-1} + b_{t-1} + sigma_u u_t + sigma_a a_t,  b_t = b_{t-1} + sigma_u u_t
Model G (geometric):  log A_t = log A_{t-1} + g_{t-1} + sigma_nu nu_t + sigma_g e_t,  g_t = g_{t-1} + sigma_nu nu_t
Both: state x = (level, trend), Q = [[1,1],[0,1]], loading G = [[sig_level, sig_trend],[0, sig_trend]],
process covariance G G'.  The level is observed exactly (no measurement error).

Implementation choices (also documented in REBUILD_JLP.md):
  * zero lower barrier on the trend = projection of the filtered trend mean onto [0, inf) after each
    measurement update (and after a pure prediction step when the observation is missing);
    covariance left unchanged;
  * each series is divided by its value in the first sample year;
  * initial state (t = first year) = (first observation, first difference y_1 - y_0), covariance
    diag(1e-8, 0.25^2); the likelihood sums prediction errors from the second observation onward;
  * missing observations: prediction step only, no update;
  * MLE: L-BFGS-B on log parameters from a 4x4 grid of starts, then a Nelder-Mead polish;
  * forecasts: from every origin t with both A_t and A_{t+h} observed, the filtered (mean, cov)
    is iterated h steps by the linear law of motion (no barrier on the forecast path); Model A
    predictive density is Normal in the level, Model G is lognormal in the level;
  * point forecasts: A_t + h b_t and A_t exp(h g_t) with filtered A_t, b_t, g_t; MSE in levels.
"""
import math
import os
import sys

import numpy as np
import openpyxl
import pandas as pd
from scipy.optimize import minimize
from scipy.stats import norm

DATA = sys.argv[1]  # bcl_database.xlsx (v2.6)
OUT = sys.argv[2]  # output directory
os.makedirs(OUT, exist_ok=True)
H = 10
Q = np.array([[1.0, 1.0], [0.0, 1.0]])
P0 = np.diag([1e-8, 0.25 ** 2])

PAPER_C2 = {
    "AUS": 0.606, "AUT": 0.470, "BEL": 0.587, "CAN": 0.629, "CHE": 0.607, "CHL": 0.692,
    "DEU": 0.376, "DNK": 0.591, "ESP": 0.418, "FIN": 0.822, "FRA": 0.560, "GBR": 0.642,
    "GRC": 0.590, "IRL": 1.276, "ITA": 0.581, "JPN": 0.452, "MEX": 0.799, "NLD": 0.580,
    "NOR": 0.788, "NZL": 0.507, "PRT": 0.553, "SWE": 0.580, "USA": 0.588,
}


# ----------------------------------------------------------------------------- data
def load_tfp():
    wb = openpyxl.load_workbook(DATA, read_only=True, data_only=True)
    ws = wb["TFP"]
    rows = list(ws.iter_rows(values_only=True))
    hdr = rows[0]
    codes = [c for c in hdr[1:] if c and c != "Euro Area"]
    col = {c: hdr.index(c) for c in codes}
    years, data = [], {c: [] for c in codes}
    for r in rows[1:]:
        if r[0] is None:
            continue
        years.append(int(str(r[0]).strip()))
        for c in codes:
            v = r[col[c]]
            data[c].append(float(v) if isinstance(v, (int, float)) else np.nan)
    return pd.DataFrame(data, index=np.array(years))


def prepare(series, start, end, omit=()):
    s = series.loc[start:end].astype(float).copy()
    s = s / s.loc[start]
    for y in omit:
        if y in s.index:
            s.loc[y] = np.nan
    return s


# ----------------------------------------------------------------------------- filter
def process_cov(sig_level, sig_trend):
    return np.array([[sig_level ** 2 + sig_trend ** 2, sig_trend ** 2],
                     [sig_trend ** 2, sig_trend ** 2]])


def kalman(y, sig_level, sig_trend, barrier=True):
    """y: 1-D array (level for A, log level for G), NaN = missing.
    Returns (loglik, filtered means (T,2), filtered covariances (T,2,2))."""
    T = len(y)
    GG = process_cov(sig_level, sig_trend)
    assert not (np.isnan(y[0]) or np.isnan(y[1])), "first two observations must be present"
    x = np.array([y[0], y[1] - y[0]])
    P = P0.copy()
    if barrier and x[1] < 0.0:
        x[1] = 0.0
    xs = np.empty((T, 2))
    Ps = np.empty((T, 2, 2))
    xs[0], Ps[0] = x, P
    ll = 0.0
    for t in range(1, T):
        xp = Q @ x
        Pp = Q @ P @ Q.T + GG
        if np.isnan(y[t]):
            x, P = xp, Pp
        else:
            F = Pp[0, 0]
            v = y[t] - xp[0]
            ll += -0.5 * (math.log(2.0 * math.pi) + math.log(F) + v * v / F)
            K = Pp[:, 0] / F
            x = xp + K * v
            P = Pp - np.outer(K, Pp[0, :])
            P = 0.5 * (P + P.T)
            P[0, :] = 0.0
            P[:, 0] = 0.0  # level observed exactly
        if barrier and x[1] < 0.0:
            x[1] = 0.0
        xs[t], Ps[t] = x, P
    return ll, xs, Ps


# ----------------------------------------------------------------------------- MLE
LOGB = (-12.0, 2.0)
STARTS = [(a, b) for a in (0.01, 0.03, 0.1, 0.3) for b in (0.0005, 0.003, 0.01, 0.03)]


def negll(logp, y, barrier):
    sl, st = np.exp(logp)
    ll, _, _ = kalman(y, sl, st, barrier)
    return -ll if np.isfinite(ll) else 1e10


def mle(y, barrier):
    res = []
    for s in STARTS:
        r = minimize(negll, np.log(np.array(s)), args=(y, barrier), method="L-BFGS-B",
                     bounds=[LOGB, LOGB])
        res.append(r)
    best = min(res, key=lambda r: r.fun)
    pol = minimize(negll, best.x, args=(y, barrier), method="Nelder-Mead",
                   options={"xatol": 1e-9, "fatol": 1e-11, "maxiter": 4000, "maxfev": 8000})
    final = pol if pol.fun <= best.fun else best
    sl, st = np.exp(final.x)
    return {
        "sig_level": sl, "sig_trend": st, "loglik": -final.fun,
        "lbfgsb_success": bool(best.success), "polish_success": bool(pol.success),
        "n_starts_ok": int(sum(r.success for r in res)),
        "n_starts_within_0p01": int(sum(abs(r.fun - final.fun) < 0.01 for r in res)),
        "trend_at_lower_bound": bool(final.x[1] < LOGB[0] + 2.0),
    }


# ----------------------------------------------------------------------------- forecasts
def shock_cov_h(GG, h):
    S = np.zeros((2, 2))
    M = np.eye(2)
    for _ in range(h):
        S += M @ GG @ M.T
        M = M @ Q
    return S


def score(levels, years, xs, Ps, sig_level, sig_trend, model, h=H):
    """Per-origin 10-step log scores and squared point-forecast errors.
    levels: observed normalised levels (NaN missing); xs/Ps filtered states (log scale for G)."""
    GG = process_cov(sig_level, sig_trend)
    S = shock_cov_h(GG, h)
    Qh = np.linalg.matrix_power(Q, h)
    out = []
    T = len(levels)
    for t in range(T - h):
        if np.isnan(levels[t]) or np.isnan(levels[t + h]):
            continue
        m = Qh @ xs[t]
        V = Qh @ Ps[t] @ Qh.T + S
        mean, sd = m[0], math.sqrt(V[0, 0])
        target = levels[t + h]
        if model == "A":
            ls = norm.logpdf(target, mean, sd)
            point = xs[t, 0] + h * xs[t, 1]
        else:
            ls = norm.logpdf(math.log(target), mean, sd) - math.log(target)
            point = math.exp(xs[t, 0]) * math.exp(h * xs[t, 1])
        out.append((int(years[t]), int(years[t + h]), ls, (point - target) ** 2))
    return pd.DataFrame(out, columns=["origin", "target", f"ls_{model}", f"se_{model}"])


def run_country(s, barrier=True, h=H):
    """s: pandas Series of normalised levels indexed by year (NaN = missing)."""
    years = s.index.values
    lev = s.values.astype(float)
    logl = np.log(lev)
    mA = mle(lev, barrier)
    mG = mle(logl, barrier)
    _, xsA, PsA = kalman(lev, mA["sig_level"], mA["sig_trend"], barrier)
    _, xsG, PsG = kalman(logl, mG["sig_level"], mG["sig_trend"], barrier)
    fA = score(lev, years, xsA, PsA, mA["sig_level"], mA["sig_trend"], "A", h)
    fG = score(lev, years, xsG, PsG, mG["sig_level"], mG["sig_trend"], "G", h)
    path = fA.merge(fG, on=["origin", "target"])
    path["cum_logBF"] = (path["ls_A"] - path["ls_G"]).cumsum()
    row = {
        "sigma_a": mA["sig_level"], "sigma_u": mA["sig_trend"], "loglik_A": mA["loglik"],
        "sigma_g": mG["sig_level"], "sigma_nu": mG["sig_trend"], "loglik_G": mG["loglik"],
        "CLS_A": path["ls_A"].sum(), "CLS_G": path["ls_G"].sum(),
        "logBF": path["ls_A"].sum() - path["ls_G"].sum(),
        "MSE_A": path["se_A"].mean(), "MSE_G": path["se_G"].mean(),
        "MSE_ratio": path["se_A"].mean() / path["se_G"].mean(),
        "n_origins": len(path),
        "A_lbfgsb_ok": mA["lbfgsb_success"], "A_polish_ok": mA["polish_success"],
        "A_starts_agree": mA["n_starts_within_0p01"], "A_trend_at_bound": mA["trend_at_lower_bound"],
        "G_lbfgsb_ok": mG["lbfgsb_success"], "G_polish_ok": mG["polish_success"],
        "G_starts_agree": mG["n_starts_within_0p01"], "G_trend_at_bound": mG["trend_at_lower_bound"],
    }
    return row, path, (xsA, xsG)


# ----------------------------------------------------------------------------- tasks
def task_us(df):
    print("=== Task 1: US check 1890-2022, omit 1942-1946, normalised 1890, barrier ===")
    s = prepare(df["USA"], 1890, 2022, omit=range(1942, 1947))
    row, path, _ = run_country(s, barrier=True)
    rows = [dict(variant="baseline: barrier, omit 1942-46", **row)]
    print(pd.Series(row).to_string())
    print("cum logBF path (last 5):")
    print(path.tail(5).to_string())
    for yr in (1960, 1980, 2000, 2012):
        sub = path[path["origin"] <= yr]
        print(f"  cum logBF through origin {yr} (target {yr+H}): {sub['cum_logBF'].iloc[-1]:.2f}")
    path.to_csv(os.path.join(OUT, "us_check_path.csv"), index=False)
    # variant: no barrier
    row_nb, _, _ = run_country(s, barrier=False)
    rows.append(dict(variant="no barrier, omit 1942-46", **row_nb))
    # variant: keep WW2 years
    s_full = prepare(df["USA"], 1890, 2022)
    row_full, _, _ = run_country(s_full, barrier=True)
    rows.append(dict(variant="barrier, WW2 years kept", **row_full))
    # variant: 1950-2022 (as in the international exercise)
    s50 = prepare(df["USA"], 1950, 2022)
    row50, _, _ = run_country(s50, barrier=True)
    rows.append(dict(variant="barrier, 1950-2022 normalised 1950", **row50))
    us = pd.DataFrame(rows)
    us.to_csv(os.path.join(OUT, "us_check.csv"), index=False)
    print(us[["variant", "sigma_u", "sigma_a", "sigma_nu", "sigma_g", "logBF", "MSE_ratio", "n_origins"]].to_string())
    return us


def task_countries(df, start, barrier, fname, omit_us_ww2=False):
    print(f"=== Countries: {start}-2022, barrier={barrier} ===")
    rows = []
    for c in df.columns:
        omit = range(1942, 1947) if (omit_us_ww2 and c == "USA") else ()
        s = prepare(df[c], start, 2022, omit=omit)
        row, _, _ = run_country(s, barrier=barrier)
        rows.append(dict(country=c, sample_start=start, sample_end=2022, barrier=barrier, **row))
        print(f"{c}: sA={row['sigma_a']:.4f} sU={row['sigma_u']:.5f} sG={row['sigma_g']:.4f} sNu={row['sigma_nu']:.5f} "
              f"logBF={row['logBF']:7.2f} MSEr={row['MSE_ratio']:.3f} n={row['n_origins']} "
              f"agreeA={row['A_starts_agree']} agreeG={row['G_starts_agree']} "
              f"boundA={row['A_trend_at_bound']} boundG={row['G_trend_at_bound']}")
    out = pd.DataFrame(rows)
    out.to_csv(os.path.join(OUT, fname), index=False)
    return out


def md_table(df, cols, fmts):
    head = "| " + " | ".join(cols) + " |\n|" + "|".join("---" for _ in cols) + "|\n"
    body = ""
    for _, r in df.iterrows():
        cells = []
        for c, f in zip(cols, fmts):
            v = r[c]
            cells.append(f.format(v) if f else str(v))
        body += "| " + " | ".join(cells) + " |\n"
    return head + body


def main():
    os.makedirs(OUT, exist_ok=True)
    df = load_tfp()
    assert list(df.columns) == list(PAPER_C2.keys()), df.columns
    us = task_us(df)
    b50 = task_countries(df, 1950, True, "countries_1950_barrier.csv")
    nb50 = task_countries(df, 1950, False, "countries_1950_nobarrier.csv")
    b90 = task_countries(df, 1890, True, "countries_1890_barrier.csv")

    # Table C2 comparison
    cmp = b50[["country", "MSE_ratio", "logBF"]].copy()
    cmp["paper_C2"] = cmp["country"].map(PAPER_C2)
    cmp["dev"] = cmp["MSE_ratio"] - cmp["paper_C2"]
    cmp["abs_dev"] = cmp["dev"].abs()
    cmp.to_csv(os.path.join(OUT, "table_c2_comparison.csv"), index=False)
    print("=== Table C2 comparison ===")
    print(cmp.sort_values("abs_dev", ascending=False).to_string())
    print(f"median |dev| = {cmp['abs_dev'].median():.4f}; mean |dev| = {cmp['abs_dev'].mean():.4f}; "
          f"max |dev| = {cmp['abs_dev'].max():.4f} ({cmp.loc[cmp['abs_dev'].idxmax(), 'country']})")
    print(f"corr(mine, paper) = {np.corrcoef(cmp['MSE_ratio'], cmp['paper_C2'])[0,1]:.4f}")

    # sign changes
    sgn = pd.DataFrame({
        "country": b50["country"],
        "logBF_1950_barrier": b50["logBF"].values,
        "logBF_1950_nobarrier": nb50["logBF"].values,
        "logBF_1890_barrier": b90["logBF"].values,
        "MSEr_1950_barrier": b50["MSE_ratio"].values,
        "MSEr_1950_nobarrier": nb50["MSE_ratio"].values,
        "MSEr_1890_barrier": b90["MSE_ratio"].values,
    })
    sgn["sign_change"] = (np.sign(sgn["logBF_1950_barrier"]) != np.sign(sgn["logBF_1950_nobarrier"])) | \
                         (np.sign(sgn["logBF_1950_barrier"]) != np.sign(sgn["logBF_1890_barrier"]))
    sgn.to_csv(os.path.join(OUT, "design_comparison.csv"), index=False)
    print("=== design comparison ===")
    print(sgn.to_string())

    # markdown tables for the write-up
    with open(os.path.join(OUT, "_tables_autogen.md"), "w") as f:
        f.write("### US check variants\n\n")
        f.write(md_table(us, ["variant", "sigma_u", "sigma_a", "sigma_nu", "sigma_g", "loglik_A", "loglik_G", "CLS_A", "CLS_G", "logBF", "MSE_A", "MSE_G", "MSE_ratio", "n_origins"],
                         [None, "{:.4f}", "{:.4f}", "{:.4f}", "{:.4f}", "{:.2f}", "{:.2f}", "{:.2f}", "{:.2f}", "{:.2f}", "{:.4f}", "{:.4f}", "{:.3f}", "{:d}"]))
        for name, d in (("1950-2022, barrier", b50), ("1950-2022, no barrier", nb50), ("1890-2022, barrier", b90)):
            f.write(f"\n### Countries, {name}\n\n")
            f.write(md_table(d, ["country", "sigma_u", "sigma_a", "sigma_nu", "sigma_g", "CLS_A", "CLS_G", "logBF", "MSE_ratio", "n_origins", "A_starts_agree", "G_starts_agree", "A_trend_at_bound", "G_trend_at_bound"],
                             [None, "{:.5f}", "{:.4f}", "{:.5f}", "{:.4f}", "{:.2f}", "{:.2f}", "{:.2f}", "{:.3f}", "{:d}", "{:d}", "{:d}", None, None]))
        f.write("\n### Table C2 comparison (1950-2022, barrier, MLE filtered states)\n\n")
        f.write(md_table(cmp.sort_values("country"), ["country", "MSE_ratio", "paper_C2", "dev"], [None, "{:.3f}", "{:.3f}", "{:+.3f}"]))
        f.write(f"\nmedian |dev| = {cmp['abs_dev'].median():.3f}, mean |dev| = {cmp['abs_dev'].mean():.3f}, max |dev| = {cmp['abs_dev'].max():.3f} ({cmp.loc[cmp['abs_dev'].idxmax(), 'country']}), corr = {np.corrcoef(cmp['MSE_ratio'], cmp['paper_C2'])[0,1]:.3f}\n")
        f.write("\n### Design comparison\n\n")
        f.write(md_table(sgn, ["country", "logBF_1950_barrier", "logBF_1950_nobarrier", "logBF_1890_barrier", "MSEr_1950_barrier", "MSEr_1950_nobarrier", "MSEr_1890_barrier", "sign_change"],
                         [None, "{:.2f}", "{:.2f}", "{:.2f}", "{:.3f}", "{:.3f}", "{:.3f}", None]))


if __name__ == "__main__":
    main()
