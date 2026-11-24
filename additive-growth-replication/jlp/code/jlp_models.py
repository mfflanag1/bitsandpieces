"""Additive (A) versus geometric (G) TFP growth, after Jones, López-Salido and
Philippon (2026), "Is Growth Additive?" (Banco de España WP 2630).

Exploratory implementation written from the paper's text (Sections 2–4, 5.2,
6.1, Appendices B.1, B.4, C). Choices the text does not fix are marked
"INTERPRETATION" and listed in notes/PREREGISTRATION.md.

Model A:  A_t = A_{t-1} + b_{t-1} + s_u u_t + s_a a_t ;  b_t = b_{t-1} + s_u u_t
Model G:  log A_t = log A_{t-1} + g_{t-1} + s_v v_t + s_g e_t ;  g_t = g_{t-1} + s_v v_t
Both: state (level-or-log, trend), transition [[1,1],[0,1]], loading
[[s_level, s_trend],[0, s_trend]]; observation exact; zero lower barrier on
the trend state (INTERPRETATION: projection of the filtered trend mean onto
[0, inf) after each update, covariance unchanged).
"""
from __future__ import annotations

import math

import numpy as np
from scipy.optimize import minimize

LOG2PI = math.log(2.0 * math.pi)


# ----------------------------------------------------------------------------
# Data
# ----------------------------------------------------------------------------
def load_bcl_tfp(path: str) -> dict[str, dict[int, float]]:
    """Sheet TFP of the BCL workbook -> {ISO3: {year: level}} (Euro Area dropped)."""
    import openpyxl

    wb = openpyxl.load_workbook(path, read_only=True, data_only=True)
    ws = wb["TFP"]
    rows = list(ws.iter_rows(values_only=True))
    codes = [c for c in rows[0][1:] if c]
    out: dict[str, dict[int, float]] = {}
    for i, code in enumerate(codes):
        if code == "Euro Area":
            continue
        d: dict[int, float] = {}
        for r in rows[1:]:
            y = r[0]
            if y is None:
                continue
            v = r[1 + i]
            if isinstance(v, (int, float)) and math.isfinite(v):
                d[int(y)] = float(v)
        out[code] = d
    return out


def make_series(d: dict[int, float], start: int, end: int, omit=()) -> tuple[np.ndarray, np.ndarray]:
    """Annual level series on [start, end], normalised to one in its first finite year."""
    years = np.arange(start, end + 1)
    y = np.array([d.get(int(t), np.nan) for t in years], dtype=float)
    for t in omit:
        y[years == t] = np.nan
    first = y[np.isfinite(y)][0]
    return years, y / first


def transform(y: np.ndarray, model: str) -> np.ndarray:
    return np.log(y) if model == "G" else y.copy()


# ----------------------------------------------------------------------------
# Constrained Kalman filter (scalar arithmetic for speed)
# ----------------------------------------------------------------------------
def kalman(z: np.ndarray, s_level: float, s_trend: float, barrier: bool = True,
           init_trend_var: float = 0.25 ** 2):
    """Filter the transformed series z (NaN = missing).

    Returns (loglik, m, P) with filtered means m[t] = (level, trend) and
    covariances P[t] (2x2). INTERPRETATION: initial state = (first obs,
    first-difference drift), covariance diag(1e-8, init_trend_var); no
    likelihood term at the first observation.
    """
    n = len(z)
    m = np.full((n, 2), np.nan)
    P = np.full((n, 2, 2), np.nan)
    fin = np.flatnonzero(np.isfinite(z))
    if len(fin) < 8:
        raise ValueError("need at least eight observations")
    first = int(fin[0])
    drift = (z[fin[1]] - z[first]) / (fin[1] - first)
    if barrier and drift < 0.0:
        drift = 0.0
    a1, a2 = float(z[first]), float(drift)
    p11, p12, p22 = 1e-8, 0.0, float(init_trend_var)
    q11 = s_level * s_level + s_trend * s_trend
    q12 = s_trend * s_trend
    q22 = s_trend * s_trend
    ll = 0.0
    for t in range(first, n):
        if t > first:
            a1 = a1 + a2
            n11 = p11 + 2.0 * p12 + p22 + q11
            n12 = p12 + p22 + q12
            n22 = p22 + q22
            p11, p12, p22 = n11, n12, n22
            v = z[t]
            if np.isfinite(v):
                innov = v - a1
                F = p11
                if not (F > 1e-14):
                    return -np.inf, m, P
                ll += -0.5 * (LOG2PI + math.log(F) + innov * innov / F)
                k1 = p11 / F
                k2 = p12 / F
                a1 += k1 * innov
                a2 += k2 * innov
                n11 = p11 - k1 * p11
                n12 = p12 - k1 * p12
                n22 = p22 - k2 * p12
                p11, p12, p22 = n11, n12, n22
                if barrier and a2 < 0.0:
                    a2 = 0.0
        m[t, 0], m[t, 1] = a1, a2
        P[t, 0, 0], P[t, 0, 1], P[t, 1, 0], P[t, 1, 1] = p11, p12, p12, p22
    return ll, m, P


def negloglik(theta_log: np.ndarray, z: np.ndarray, barrier: bool) -> float:
    s_level, s_trend = np.exp(theta_log)
    ll, _, _ = kalman(z, s_level, s_trend, barrier)
    return -ll if np.isfinite(ll) else 1e100


def mle(z: np.ndarray, barrier: bool = True) -> dict:
    """Maximum likelihood for (s_level, s_trend).

    The barrier kinks the likelihood and interior modes can be narrow (Finland:
    (0.036, 0.040) against a local optimum at (0.058, 0.007); Chile: (0.063,
    0.016) against a boundary optimum at (0.069, 0) only 0.015 log-likelihood
    units lower). Search: L-BFGS-B on log parameters from a 4x4 scale-free grid
    of starts (as in the independent reconstruction, whose 45x45 grid check
    confirmed global maxima for all 23 countries) plus three scale-based starts,
    then a Nelder-Mead polish of the best point. (Rewritten 1 Nov after the
    reconstruction found higher likelihoods in five countries.)
    """
    fin = z[np.isfinite(z)]
    scale = max(float(np.std(np.diff(fin))), 1e-3)
    starts = [np.log([scale * 0.8, scale * 0.08]), np.log([scale, scale * 0.02]), np.log([scale * 0.5, scale * 0.2])]
    starts += [np.log([a, b]) for a in (0.01, 0.03, 0.1, 0.3) for b in (0.0005, 0.003, 0.02, 0.1)]
    bounds = [(-13.8, 0.0), (-13.8, 0.0)]
    best = None
    for s0 in starts:
        r = minimize(negloglik, s0, args=(z, barrier), method="L-BFGS-B", bounds=bounds, options={"maxiter": 2000})
        if best is None or r.fun < best.fun:
            best = r
    r = minimize(negloglik, best.x, args=(z, barrier), method="Nelder-Mead",
                 options={"xatol": 1e-7, "fatol": 1e-9, "maxiter": 4000})
    if r.fun < best.fun:
        best = r
    s_level, s_trend = np.exp(best.x)
    return {"s_level": float(s_level), "s_trend": float(s_trend), "loglik": float(-best.fun), "converged": bool(best.success)}


# ----------------------------------------------------------------------------
# Metropolis–Hastings posterior (uniform priors, t(12) random-walk proposals)
# ----------------------------------------------------------------------------
def _hessian_fd(f, x: np.ndarray, rel: float = 1e-3) -> np.ndarray:
    k = len(x)
    H = np.zeros((k, k))
    h = np.maximum(np.abs(x) * rel, 1e-7)
    f0 = f(x)
    for i in range(k):
        for j in range(i, k):
            ei = np.zeros(k); ei[i] = h[i]
            ej = np.zeros(k); ej[j] = h[j]
            if i == j:
                H[i, i] = (f(x + ei) - 2 * f0 + f(x - ei)) / (h[i] ** 2)
            else:
                H[i, j] = H[j, i] = (f(x + ei + ej) - f(x + ei - ej) - f(x - ei + ej) + f(x - ei - ej)) / (4 * h[i] * h[j])
    return H


def mh_sample(z: np.ndarray, barrier: bool = True, n_burn: int = 10000, n_keep: int = 30000, thin: int = 30,
              prior_upper: float = 1.0, seed: int = 0, adapt_every: int = 500) -> dict:
    """Random-walk MH on (s_level, s_trend) with uniform prior on (0, prior_upper]^2.

    Proposal: theta' = theta + kappa * chol(H^-1) * eps, eps ~ multivariate t(12);
    kappa adapted during burn-in toward 30 percent acceptance (Appendix B.4).
    """
    rng = np.random.default_rng(seed)
    fit = mle(z, barrier)
    theta = np.array([fit["s_level"], fit["s_trend"]])

    def nll(th):
        if np.any(th <= 0) or np.any(th > prior_upper):
            return np.inf
        ll, _, _ = kalman(z, th[0], th[1], barrier)
        return -ll if np.isfinite(ll) else np.inf

    # Proposal scale: inverse Hessian at an interior MLE; at a boundary MLE
    # (trend sigma at zero, where the Hessian is undefined) use fixed scales
    # tied to the series' difference standard deviation. (Repaired 1 Nov after
    # the adversarial review found the earlier 1e-4 fallback too small at the
    # boundary, which produced split-half failures for DNK, NZL and USA.)
    fin = z[np.isfinite(z)]
    scale = max(float(np.std(np.diff(fin))), 1e-3)
    fallback = np.diag([0.15 * max(theta[0], 0.2 * scale), 0.5 * max(theta[1], 0.05 * scale)])
    interior = bool(np.all(theta > 1e-4))
    L = fallback
    if interior:
        with np.errstate(all="ignore"):
            H = _hessian_fd(nll, theta)
        try:
            if np.all(np.isfinite(H)):
                Hinv = np.linalg.inv(H)
                if np.all(np.linalg.eigvalsh(Hinv) > 0):
                    L = np.linalg.cholesky(Hinv)
        except np.linalg.LinAlgError:
            L = fallback
    kappa = 2.38 / math.sqrt(2.0)
    cur = nll(theta)
    draws = []
    acc_burn = 0
    acc_keep = 0
    n_total = n_burn + n_keep
    acc_window = 0
    for it in range(n_total):
        eps = rng.standard_normal(2) / math.sqrt(rng.chisquare(12) / 12.0)
        prop = theta + kappa * (L @ eps)
        pn = nll(prop)
        if pn < np.inf and math.log(rng.uniform()) < cur - pn:
            theta, cur = prop, pn
            if it < n_burn:
                acc_burn += 1
            else:
                acc_keep += 1
            acc_window += 1
        if it < n_burn and (it + 1) % adapt_every == 0:
            rate = acc_window / adapt_every
            kappa *= math.exp(rate - 0.30)
            acc_window = 0
        if it >= n_burn and (it - n_burn) % thin == 0:
            draws.append(theta.copy())
    draws = np.array(draws)
    half = len(draws) // 2
    iqr = np.subtract(*np.percentile(draws, [75, 25], axis=0))
    split_diff = np.abs(np.median(draws[:half], axis=0) - np.median(draws[half:], axis=0))
    return {
        "draws": draws,
        "mle": fit,
        "acceptance_keep": acc_keep / n_keep,
        "acceptance_burn": acc_burn / n_burn,
        "kappa": kappa,
        "split_half_ok": bool(np.all(split_diff <= 0.2 * np.maximum(iqr, 1e-12))),
        "median": np.median(draws, axis=0),
    }


# ----------------------------------------------------------------------------
# Forecasts and scores
# ----------------------------------------------------------------------------
def forecast_from_state(a1: float, a2: float, p11: float, p12: float, p22: float,
                        s_level: float, s_trend: float, h: int) -> tuple[float, float]:
    """Iterate the law of motion h steps; return (mean, variance) of the transformed level."""
    q11 = s_level * s_level + s_trend * s_trend
    q12 = s_trend * s_trend
    q22 = s_trend * s_trend
    for _ in range(h):
        a1 = a1 + a2
        n11 = p11 + 2.0 * p12 + p22 + q11
        n12 = p12 + p22 + q12
        n22 = p22 + q22
        p11, p12, p22 = n11, n12, n22
    return a1, p11


def score_path(y: np.ndarray, model: str, s_level: float, s_trend: float, h: int = 10, barrier: bool = True,
               origins: np.ndarray | None = None):
    """Per-origin log predictive score of the LEVEL y[t+h], point forecast, trend at origin.

    Model A: Gaussian density of the level. Model G: lognormal density of the
    level (Gaussian in logs with the Jacobian -log y[t+h]).
    Returns dict with arrays over origins: idx, log_score, point, trend, mean_tr, var_tr.
    """
    z = transform(y, model)
    ll, m, P = kalman(z, s_level, s_trend, barrier)
    n = len(y)
    if origins is None:
        origins = np.array([t for t in range(n - h) if np.isfinite(z[t]) and np.isfinite(m[t, 0]) and np.isfinite(y[t + h])])
    ls = np.empty(len(origins)); pt = np.empty(len(origins)); tr = np.empty(len(origins))
    mu = np.empty(len(origins)); va = np.empty(len(origins))
    for k, t in enumerate(origins):
        mean, var = forecast_from_state(m[t, 0], m[t, 1], P[t, 0, 0], P[t, 0, 1], P[t, 1, 1], s_level, s_trend, h)
        target = y[t + h]
        if model == "A":
            ls[k] = -0.5 * (LOG2PI + math.log(var) + (target - mean) ** 2 / var)
            pt[k] = mean
        else:
            lt = math.log(target)
            ls[k] = -0.5 * (LOG2PI + math.log(var) + (lt - mean) ** 2 / var) - lt
            pt[k] = math.exp(mean)
        tr[k] = m[t, 1]; mu[k] = mean; va[k] = var
    return {"origins": origins, "log_score": ls, "point": pt, "trend": tr, "mean_tr": mu, "var_tr": va, "loglik": ll}


def common_origins(y: np.ndarray, h: int) -> np.ndarray:
    return np.array([t for t in range(len(y) - h) if np.isfinite(y[t]) and np.isfinite(y[t + h])])


def plugin_comparison(y: np.ndarray, h: int = 10, barrier: bool = True) -> dict:
    """Full-sample MLE plug-in: log BF (A vs G), MSE ratio, parameters."""
    org = common_origins(y, h)
    out = {}
    for model in ("A", "G"):
        fit = mle(transform(y, model), barrier)
        sp = score_path(y, model, fit["s_level"], fit["s_trend"], h, barrier, org)
        out[model] = {"fit": fit, "sp": sp}
    lbf = float(np.sum(out["A"]["sp"]["log_score"] - out["G"]["sp"]["log_score"]))
    target = y[org + h]
    mse_a = float(np.mean((target - out["A"]["sp"]["point"]) ** 2))
    mse_g = float(np.mean((target - out["G"]["sp"]["point"]) ** 2))
    return {"log_bf": lbf, "mse_ratio": mse_a / mse_g, "mse_a": mse_a, "mse_g": mse_g, "n_origins": int(len(org)),
            "A": out["A"]["fit"], "G": out["G"]["fit"], "paths": out}


def calibrated_variance_log_bf(y: np.ndarray, pathsA: dict, pathsG: dict, h: int = 10) -> float:
    """Replace each model's predictive variance with its realised mean squared error
    (levels for A, logs for G): isolates conditional-mean dynamics (pre-registered O4)."""
    org = pathsA["origins"]; target = y[org + h]
    eA = target - pathsA["mean_tr"]; vA = float(np.mean(eA ** 2))
    eG = np.log(target) - pathsG["mean_tr"]; vG = float(np.mean(eG ** 2))
    sA = -0.5 * (LOG2PI + math.log(vA) + eA ** 2 / vA)
    sG = -0.5 * (LOG2PI + math.log(vG) + eG ** 2 / vG) - np.log(target)
    return float(np.sum(sA - sG))


def posterior_weight(log_bf: float, prior_g: float = 0.9, gamma: float = 0.25) -> float:
    pa = 1.0 - prior_g
    x = pa * math.exp(gamma * log_bf)
    return x / (x + prior_g)


def bayesian_comparison(y: np.ndarray, h: int = 10, barrier: bool = True, seed: int = 0, **mh_kw) -> dict:
    """JLP's posterior-predictive comparison: per-draw CLS paths (median across draws)
    and pooled posterior predictive; posterior-median filtered states for Table C2."""
    org = common_origins(y, h)
    res = {}
    for model, sd in (("A", seed), ("G", seed + 1)):
        z = transform(y, model)
        chain = mh_sample(z, barrier, seed=sd, **mh_kw)
        D = chain["draws"]
        S = np.empty((len(D), len(org))); TR = np.empty((len(D), len(org)))
        for i, (sl, st) in enumerate(D):
            sp = score_path(y, model, sl, st, h, barrier, org)
            S[i] = sp["log_score"]; TR[i] = sp["trend"]
        res[model] = {"chain": chain, "scores": S, "trend_median": np.median(TR, axis=0)}
    SA, SG = res["A"]["scores"], res["G"]["scores"]
    per_draw_final = np.sum(SA - SG, axis=1)
    # pooled: average densities across draws per origin, then log, then sum
    def pooled(S):
        mx = S.max(axis=0)
        return np.sum(mx + np.log(np.mean(np.exp(S - mx), axis=0)))
    pooled_lbf = float(pooled(SA) - pooled(SG))
    median_lbf = float(np.median(per_draw_final))
    # Table C2 style MSE with posterior-median filtered trends
    target = y[org + h]
    fa = y[org] + h * res["A"]["trend_median"]
    fg = y[org] * np.exp(h * res["G"]["trend_median"])
    mse_ratio = float(np.mean((target - fa) ** 2) / np.mean((target - fg) ** 2))
    return {
        "log_bf_median": median_lbf, "log_bf_pooled": pooled_lbf,
        "log_bf_draw_q05": float(np.percentile(per_draw_final, 5)), "log_bf_draw_q95": float(np.percentile(per_draw_final, 95)),
        "weight_A_median": posterior_weight(median_lbf), "weight_A_pooled": posterior_weight(pooled_lbf),
        "mse_ratio_postmedian": mse_ratio, "n_origins": int(len(org)),
        "A": {"median": res["A"]["chain"]["median"].tolist(), "acc": res["A"]["chain"]["acceptance_keep"], "split_ok": res["A"]["chain"]["split_half_ok"], "mle": res["A"]["chain"]["mle"]},
        "G": {"median": res["G"]["chain"]["median"].tolist(), "acc": res["G"]["chain"]["acceptance_keep"], "split_ok": res["G"]["chain"]["split_half_ok"], "mle": res["G"]["chain"]["mle"]},
        "cls_path_median": np.median(np.cumsum(SA - SG, axis=1), axis=0),
        "origins": org,
    }


def recursive_comparison(y: np.ndarray, h: int = 10, barrier: bool = True, min_obs: int = 20) -> dict:
    """Expanding-window MLE re-estimated at every origin (no look-ahead), as JLP 6.1.1 for the US."""
    n = len(y)
    rows = []
    for t in range(n - h):
        hist = y[: t + 1]
        if np.sum(np.isfinite(hist)) < min_obs or not np.isfinite(y[t]) or not np.isfinite(y[t + h]):
            continue
        rec = {}
        for model in ("A", "G"):
            z = transform(hist, model)
            fit = mle(z, barrier)
            ll, m, P = kalman(z, fit["s_level"], fit["s_trend"], barrier)
            mean, var = forecast_from_state(m[t, 0], m[t, 1], P[t, 0, 0], P[t, 0, 1], P[t, 1, 1], fit["s_level"], fit["s_trend"], h)
            target = y[t + h]
            if model == "A":
                ls = -0.5 * (LOG2PI + math.log(var) + (target - mean) ** 2 / var); pt = mean
            else:
                lt = math.log(target)
                ls = -0.5 * (LOG2PI + math.log(var) + (lt - mean) ** 2 / var) - lt; pt = math.exp(mean)
            rec[model] = (ls, pt, fit["s_level"], fit["s_trend"])
        rows.append({"t": t, "target": y[t + h], "lsA": rec["A"][0], "lsG": rec["G"][0], "ptA": rec["A"][1], "ptG": rec["G"][1]})
    if not rows:
        return {"log_bf": float("nan"), "mse_ratio": float("nan"), "n_origins": 0}
    lsA = np.array([r["lsA"] for r in rows]); lsG = np.array([r["lsG"] for r in rows])
    tg = np.array([r["target"] for r in rows]); pa = np.array([r["ptA"] for r in rows]); pg = np.array([r["ptG"] for r in rows])
    return {"log_bf": float(np.sum(lsA - lsG)), "mse_ratio": float(np.mean((tg - pa) ** 2) / np.mean((tg - pg) ** 2)),
            "n_origins": len(rows), "first_origin_index": rows[0]["t"]}
