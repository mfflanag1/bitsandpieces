#!/usr/bin/env python3
"""Adversarial re-check of the JLP international comparison (written independently
of code/jlp_models.py; matrix-form filter, own optimizer, own scoring).

Usage: python3 adv_check.py [chain]   -- 'chain' additionally re-samples the Denmark
model-A posterior with a differently scaled random-walk sampler.
"""
import json, math, sys
import numpy as np, pandas as pd
from scipy.optimize import minimize
from scipy.stats import spearmanr, pearsonr
import openpyxl

BASE = sys.argv[2] if len(sys.argv) > 2 else str(__import__("pathlib").Path(__file__).resolve().parents[1])  # jlp/ folder; reads output/ and rebuild/ there
DATA = sys.argv[1]  # bcl_database.xlsx (v2.6)
H = 10
L2P = math.log(2 * math.pi)


def load():
    ws = openpyxl.load_workbook(DATA, read_only=True, data_only=True)["TFP"]
    rows = list(ws.iter_rows(values_only=True))
    codes = rows[0][1:]
    out = {}
    for j, c in enumerate(codes):
        if not c or c == "Euro Area":
            continue
        out[c] = {int(r[0]): float(r[1 + j]) for r in rows[1:] if r[0] is not None and isinstance(r[1 + j], (int, float))}
    return out


def series(d, start=1950, end=2022):
    yrs = np.arange(start, end + 1)
    y = np.array([d[t] for t in yrs], float)
    return yrs, y / y[0]


def kf(z, sl, st, barrier=True, p_trend0=0.25 ** 2):
    """Matrix-form Kalman filter. State (level, trend); T=[[1,1],[0,1]]; R=[[sl,st],[0,st]];
    exact observation of the level. Init: (z0, z1-z0), P=diag(1e-8,p_trend0); likelihood from t=1.
    Barrier: project filtered trend mean onto [0,inf) after each update (covariance unchanged)."""
    T = np.array([[1.0, 1.0], [0.0, 1.0]])
    R = np.array([[sl, st], [0.0, st]])
    Q = R @ R.T
    Hm = np.array([1.0, 0.0])
    a = np.array([z[0], z[1] - z[0]])
    if barrier:
        a[1] = max(a[1], 0.0)
    P = np.diag([1e-8, p_trend0])
    n = len(z)
    A = np.zeros((n, 2)); PP = np.zeros((n, 2, 2))
    A[0] = a; PP[0] = P
    ll = 0.0
    for t in range(1, n):
        a = T @ a
        P = T @ P @ T.T + Q
        F = Hm @ P @ Hm
        if F <= 1e-14:
            return -np.inf, A, PP
        v = z[t] - Hm @ a
        ll += -0.5 * (L2P + math.log(F) + v * v / F)
        K = P @ Hm / F
        a = a + K * v
        P = P - np.outer(K, Hm @ P)
        if barrier:
            a[1] = max(a[1], 0.0)
        A[t] = a; PP[t] = P
    return ll, A, PP


def nll(lp, z, barrier):
    ll, _, _ = kf(z, math.exp(lp[0]), math.exp(lp[1]), barrier)
    return -ll if np.isfinite(ll) else 1e10


def mle(z, barrier=True):
    """Own search: 7x7 grid of starts in log space + L-BFGS-B + Nelder-Mead polish; then a
    dense 80x80 grid evaluation to confirm nothing higher exists."""
    best = None
    for a in np.log([0.005, 0.01, 0.02, 0.04, 0.08, 0.15, 0.3]):
        for b in np.log([1e-4, 5e-4, 2e-3, 6e-3, 0.015, 0.04, 0.1]):
            r = minimize(nll, [a, b], args=(z, barrier), method="L-BFGS-B", bounds=[(-14, 0), (-14, 0)])
            if best is None or r.fun < best.fun:
                best = r
    r = minimize(nll, best.x, args=(z, barrier), method="Nelder-Mead", options={"xatol": 1e-8, "fatol": 1e-10, "maxiter": 5000})
    if r.fun < best.fun:
        best = r
    # dense grid check
    ga = np.linspace(math.log(0.003), math.log(0.4), 80); gb = np.linspace(math.log(1e-5), math.log(0.2), 80)
    G = np.array([[nll([x, y], z, barrier) for y in gb] for x in ga])
    i, j = np.unravel_index(G.argmin(), G.shape)
    return dict(sl=math.exp(best.x[0]), st=math.exp(best.x[1]), ll=-best.fun, grid_best_ll=-G.min(),
                grid_pt=(math.exp(ga[i]), math.exp(gb[j])))


def fc(a, P, sl, st, h):
    T = np.array([[1.0, 1.0], [0.0, 1.0]]); R = np.array([[sl, st], [0.0, st]]); Q = R @ R.T
    for _ in range(h):
        a = T @ a; P = T @ P @ T.T + Q
    return a[0], P[0, 0]


def scores(y, model, sl, st, barrier=True):
    z = np.log(y) if model == "G" else y
    ll, A, PP = kf(z, sl, st, barrier)
    n = len(y); org = np.arange(n - H)
    ls = np.zeros(len(org)); pt = np.zeros(len(org)); mu = np.zeros(len(org)); va = np.zeros(len(org))
    for k, t in enumerate(org):
        m, v = fc(A[t], PP[t], sl, st, H)
        tgt = y[t + H]
        if model == "A":
            ls[k] = -0.5 * (L2P + math.log(v) + (tgt - m) ** 2 / v); pt[k] = m
        else:
            lt = math.log(tgt)
            ls[k] = -0.5 * (L2P + math.log(v) + (lt - m) ** 2 / v) - lt; pt[k] = math.exp(m)
        mu[k] = m; va[k] = v
    return dict(ls=ls, pt=pt, mu=mu, va=va, ll=ll, tgt=y[org + H], trend=A[org, 1])


def plugin(y, barrier=True, fixA=None, fixG=None):
    out = {}
    for mdl, fix in (("A", fixA), ("G", fixG)):
        z = np.log(y) if mdl == "G" else y
        if fix is None:
            f = mle(z, barrier); sl, st = f["sl"], f["st"]
        else:
            sl, st = fix; f = dict(sl=sl, st=st, ll=kf(z, sl, st, barrier)[0])
        out[mdl] = dict(fit=f, sp=scores(y, mdl, sl, st, barrier))
    lbf = float(np.sum(out["A"]["sp"]["ls"] - out["G"]["sp"]["ls"]))
    tgt = out["A"]["sp"]["tgt"]
    mseA = np.mean((tgt - out["A"]["sp"]["pt"]) ** 2); mseG = np.mean((tgt - out["G"]["sp"]["pt"]) ** 2)
    # mean-only comparison: both models Gaussian IN LEVELS with constant variance = own realised level MSE
    n = len(tgt)
    mean_only_lbf = -0.5 * n * math.log(mseA / mseG)
    # calibrated-variance as implemented by the author (G keeps lognormal shape)
    eA = tgt - out["A"]["sp"]["mu"]; vA = np.mean(eA ** 2)
    eG = np.log(tgt) - out["G"]["sp"]["mu"]; vG = np.mean(eG ** 2)
    cal = float(np.sum(-0.5 * (L2P + math.log(vA) + eA ** 2 / vA)) - np.sum(-0.5 * (L2P + math.log(vG) + eG ** 2 / vG) - np.log(tgt)))
    # calibration: mean standardised squared 10-year errors
    calA = float(np.mean(eA ** 2 / out["A"]["sp"]["va"])); calG = float(np.mean(eG ** 2 / out["G"]["sp"]["va"]))
    # spread-term decomposition: sum of -0.5 log var (in LEVEL units for G: var_log * target^2 approx via Jacobian)
    spreadA = float(np.sum(-0.5 * np.log(out["A"]["sp"]["va"])))
    spreadG = float(np.sum(-0.5 * np.log(out["G"]["sp"]["va"]) - np.log(tgt)))
    return dict(lbf=lbf, mse_ratio=mseA / mseG, A=out["A"]["fit"], G=out["G"]["fit"], mean_only_lbf=mean_only_lbf,
                calvar_lbf_author_style=cal, msse_A=calA, msse_G=calG, spread_term_A_minus_G=spreadA - spreadG)


def main():
    data = load()
    main_csv = pd.read_csv(f"{BASE}/output_original/countries_main.csv").set_index("country")
    reb = pd.read_csv(f"{BASE}/rebuild/output_original/countries_1950_barrier.csv").set_index("country")
    res = {}
    print("=== Task 1: independent plug-in, 1950-2022, barrier ===")
    for c in ["NOR", "FIN", "CHL"]:
        yrs, y = series(data[c])
        p = plugin(y, True)
        m = main_csv.loc[c]; r = reb.loc[c]
        res[c] = dict(own_lbf=p["lbf"], author_lbf=float(m.d_logbf_1950_barrier_plugin), rebuild_lbf=float(r.logBF),
                      own_mse=p["mse_ratio"], author_mse=float(m.d_mse_ratio_1950_barrier_plugin), rebuild_mse=float(r.MSE_ratio),
                      own_A=(p["A"]["sl"], p["A"]["st"], p["A"]["ll"], p["A"]["grid_best_ll"], p["A"]["grid_pt"]),
                      author_A=(float(m.mle_A_s_level), float(m.mle_A_s_trend)), rebuild_A=(float(r.sigma_a), float(r.sigma_u), float(r.loglik_A)),
                      own_G=(p["G"]["sl"], p["G"]["st"], p["G"]["ll"], p["G"]["grid_best_ll"], p["G"]["grid_pt"]),
                      author_G=(float(m.mle_G_s_level), float(m.mle_G_s_trend)), rebuild_G=(float(r.sigma_g), float(r.sigma_nu), float(r.loglik_G)),
                      mean_only_lbf=p["mean_only_lbf"], calvar_author_style=p["calvar_lbf_author_style"], author_calvar=float(m.o4_logbf_calibrated_variance),
                      msse_A=p["msse_A"], msse_G=p["msse_G"], spread_A_minus_G=p["spread_term_A_minus_G"])
        for k, v in res[c].items():
            print(f"  {c} {k}: {v}")
    print("\n=== Task 1b: near-tied optima (own filter) ===")
    yrs, y = series(data["CHL"])
    p_int = plugin(y, True, fixA=(0.062591, 0.015601), fixG=(0.035354, 0.009432))
    p_bnd = plugin(y, True, fixA=(0.069257, 1e-10), fixG=(0.035354, 0.009432))
    print(f"  CHL interior A ll {p_int['A']['ll']:.4f} lbf {p_int['lbf']:.2f} mse {p_int['mse_ratio']:.3f} | boundary A ll {p_bnd['A']['ll']:.4f} lbf {p_bnd['lbf']:.2f} mse {p_bnd['mse_ratio']:.3f}")
    yrs, y = series(data["FIN"])
    p_hi = plugin(y, True, fixA=(0.036291, 0.040036), fixG=(0.021402, 0.002504))
    p_lo = plugin(y, True, fixA=(0.057714, 0.007363), fixG=(0.021402, 0.002504))
    # does the barrier bind at the low mode?
    _, Ahi, _ = kf(y, 0.036291, 0.040036, True); _, Ahi_nb, _ = kf(y, 0.036291, 0.040036, False)
    _, Alo, _ = kf(y, 0.057714, 0.007363, True); _, Alo_nb, _ = kf(y, 0.057714, 0.007363, False)
    print(f"  FIN ridge A ll {p_hi['A']['ll']:.4f} lbf {p_hi['lbf']:.2f} mse {p_hi['mse_ratio']:.3f} barrier-binding years {(Ahi_nb[:,1]<0).sum()} | "
          f"low mode A ll {p_lo['A']['ll']:.4f} lbf {p_lo['lbf']:.2f} mse {p_lo['mse_ratio']:.3f} barrier-binding years {(Alo_nb[:,1]<0).sum()}")
    res["near_tied"] = dict(CHL_interior=(p_int["A"]["ll"], p_int["lbf"]), CHL_boundary=(p_bnd["A"]["ll"], p_bnd["lbf"]),
                            FIN_ridge=(p_hi["A"]["ll"], p_hi["lbf"], int((Ahi_nb[:, 1] < 0).sum())), FIN_low=(p_lo["A"]["ll"], p_lo["lbf"], int((Alo_nb[:, 1] < 0).sum())))

    print("\n=== Task 2: heteroskedasticity correlation robustness ===")
    rows = []
    for c in sorted(main_csv.index):
        yrs, y = series(data[c]); dy = np.diff(y); dl = np.diff(np.log(y)); yy = yrs[1:]
        rows.append(dict(country=c,
                         lvl_1990=np.std(dy[yy >= 1990]) / np.std(dy[yy <= 1982]), log_1990=np.std(dl[yy >= 1990]) / np.std(dl[yy <= 1982]),
                         lvl_1985=np.std(dy[yy >= 1985]) / np.std(dy[yy < 1985]), log_1985=np.std(dl[yy >= 1985]) / np.std(dl[yy < 1985]),
                         level_ratio=np.mean(y[yrs >= 1990]) / np.mean(y[yrs <= 1982]),
                         lbf=float(main_csv.loc[c, "e_logbf_bayes_median"]), mse=float(main_csv.loc[c, "f_mse_ratio_postmedian"]),
                         plug=float(main_csv.loc[c, "d_logbf_1950_barrier_plugin"])))
    h = pd.DataFrame(rows).set_index("country")
    h["scaling_index"] = np.log(h.lvl_1990) / np.log(h.level_ratio)   # 0 = additive variance, 1 = geometric variance
    het = {}
    for col in ["lvl_1990", "log_1990", "lvl_1985", "log_1985", "scaling_index"]:
        for drop in [None, "IRL"]:
            s = h.drop(index=drop) if drop else h
            pr = pearsonr(s[col], s.lbf); sr = spearmanr(s[col], s.lbf)
            key = f"{col}{'_noIRL' if drop else ''}"
            het[key] = dict(pearson=pr[0], p=pr[1], spearman=sr[0], sp_p=sr[1])
            print(f"  {key:22s} pearson {pr[0]:+.3f} (p={pr[1]:.3f})  spearman {sr[0]:+.3f} (p={sr[1]:.3f})")
    # sign agreement: does ratio>1 predict density-geometric?
    print("  countries with level ratio > 1.15:", h[h.lvl_1990 > 1.15].index.tolist(), "lbf:", h[h.lvl_1990 > 1.15].lbf.round(1).tolist())
    print("  density-geometric countries' log-change ratios:", h[h.lbf < 0].log_1990.round(2).to_dict())
    print("  scaling index (0 additive, 1 geometric):", h.scaling_index.round(2).to_dict())
    res["het"] = het
    res["het_table"] = h.round(3).to_dict()

    print("\n=== Task 3: N1 like-for-like accounting ===")
    thr = 4 * math.log(9)  # weight >= 0.5 iff logBF >= 4 ln 9 = 8.789 under pi_G=0.9, gamma=0.25
    n_o1 = int((main_csv.e_logbf_bayes_median >= thr).sum()); n_o1p = int((main_csv.e_logbf_bayes_pooled >= thr).sum())
    n_o2 = int((main_csv.d_logbf_1950_barrier_plugin >= thr).sum()); n_same = int((main_csv.o3_logbf_plugin_same_origins20 >= thr).sum())
    n_rec = int((main_csv.o3_logbf_recursive20 >= thr).sum()); n_rec15 = int((main_csv.o3_logbf_recursive15 >= thr).sum())
    print(f"  threshold logBF {thr:.3f}; counts weight>=0.5: O1 median {n_o1}, O1 pooled {n_o1p}, O2 plug-in {n_o2}, plug-in same origins {n_same}, recursive20 {n_rec}, recursive15 {n_rec15}")
    sign_changes = main_csv.index[np.sign(main_csv.o3_logbf_recursive20) != np.sign(main_csv.e_logbf_bayes_median)].tolist()
    big_moves = main_csv.index[(main_csv.o3_logbf_recursive20 - main_csv.o3_logbf_plugin_same_origins20).abs() > 10].tolist()
    print(f"  recursive vs Bayesian sign changes: {sign_changes}; |recursive - plug-in same origins| > 10: {big_moves}")
    # N2 as pre-registered vs with plug-in density
    vd_b = main_csv.index[(main_csv.e_logbf_bayes_median > 0) & (main_csv.o4_logbf_calibrated_variance < 0)].tolist()
    vd_p = main_csv.index[(main_csv.d_logbf_1950_barrier_plugin > 0) & (main_csv.o4_logbf_calibrated_variance < 0)].tolist()
    print(f"  N2 variance-driven (bayes density): {vd_b}; (plug-in density): {vd_p}")
    # mean-only identity: sign(mean-only lbf) == sign(-log mse ratio) always
    res["N1"] = dict(thr=thr, o1=n_o1, o1_pooled=n_o1p, o2=n_o2, plug_same=n_same, rec20=n_rec, rec15=n_rec15, sign_changes=sign_changes, big_moves=big_moves)
    json.dump(res, open(f"{BASE}/review/adv_check_results.json", "w"), indent=1, default=lambda o: float(o) if isinstance(o, (np.floating,)) else str(o))


def chain_check():
    """Re-sample Denmark model A with a random walk on sigma directly (uniform prior on (0,1]),
    proposal sd fixed per parameter from a pilot, 60k iterations; compare the posterior median
    of the per-draw log BF with the author's 12.96 and test split-half on sigma_u."""
    data = load(); yrs, y = series(data["DNK"])
    rng = np.random.default_rng(7)
    def lp(th):
        if th[0] <= 0 or th[1] <= 0 or th[0] > 1 or th[1] > 1:
            return -np.inf
        return kf(y, th[0], th[1], True)[0]
    th = np.array([0.031, 0.002]); cur = lp(th); sd = np.array([0.003, 0.0015])
    draws = []; acc = 0; N = 60000; burn = 10000
    for it in range(N):
        prop = th + sd * rng.standard_normal(2)
        pn = lp(prop)
        if pn > -np.inf and math.log(rng.uniform()) < pn - cur:
            th, cur = prop, pn; acc += 1
        if it >= burn and (it - burn) % 50 == 0:
            draws.append(th.copy())
    D = np.array(draws); half = len(D) // 2
    iqr = np.subtract(*np.percentile(D, [75, 25], axis=0)); sd_diff = np.abs(np.median(D[:half], axis=0) - np.median(D[half:], axis=0))
    print(f"  DNK A own chain: acc {acc/N:.2f}, n draws {len(D)}, median {np.median(D,axis=0)}, IQR {iqr}, split-half diff {sd_diff}, ok {np.all(sd_diff <= 0.2*iqr)}")
    print(f"  quantiles sigma_u: {np.percentile(D[:,1],[5,25,50,75,95])}")
    # per-draw log BF against G at its posterior median (author: 0.018338, 0.00148)
    spG = scores(y, "G", 0.018338, 0.00148, True)
    lbfs = np.array([np.sum(scores(y, "A", a, b, True)["ls"] - spG["ls"]) for a, b in D])
    print(f"  per-draw logBF (G fixed at post median): median {np.median(lbfs):.2f}, 5-95 {np.percentile(lbfs,[5,95])}; author median 12.96 (long chain 13.04)")
    # second seed for stability
    json.dump(dict(acc=acc / N, median=np.median(D, axis=0).tolist(), iqr=iqr.tolist(), split_diff=sd_diff.tolist(), ok=bool(np.all(sd_diff <= 0.2 * iqr)),
                   lbf_median=float(np.median(lbfs)), lbf_q=np.percentile(lbfs, [5, 25, 75, 95]).tolist()), open(f"{BASE}/review/adv_chain_dnk.json", "w"), indent=1)


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "chain":
        chain_check()
    else:
        main()
