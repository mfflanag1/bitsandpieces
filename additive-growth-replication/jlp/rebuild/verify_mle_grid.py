#!/usr/bin/env python3
"""Grid check of the barrier-design MLEs where fewer than 12 of 16 L-BFGS-B starts agreed.
For each flagged (design, country, model): evaluate the log likelihood on a 45x45 grid over
log sigma_level in [-6, 0] and log sigma_trend in [-12, -1], polish the grid maximum with
Nelder-Mead, and compare with the optimizer's value."""
import sys, os
import numpy as np, pandas as pd
from scipy.optimize import minimize
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rebuild_jlp as R

df = R.load_tfp()
designs = [("countries_1950_barrier.csv", 1950), ("countries_1890_barrier.csv", 1890)]
g1 = np.linspace(-6, 0, 45); g2 = np.linspace(-12, -1, 45)
rows = []
for fname, start in designs:
    tab = pd.read_csv(os.path.join(R.OUT, fname))
    for _, r in tab.iterrows():
        s = R.prepare(df[r["country"]], start, 2022)
        for model, agree in (("A", r["A_starts_agree"]), ("G", r["G_starts_agree"])):
            if agree >= 12:
                continue
            y = s.values if model == "A" else np.log(s.values)
            ll_opt = r["loglik_A"] if model == "A" else r["loglik_G"]
            best = (-np.inf, None)
            for a in g1:
                for b in g2:
                    v = -R.negll(np.array([a, b]), y, True)
                    if v > best[0]:
                        best = (v, (a, b))
            pol = minimize(R.negll, np.array(best[1]), args=(y, True), method="Nelder-Mead",
                           options={"xatol": 1e-9, "fatol": 1e-11, "maxiter": 4000})
            ll_grid = -pol.fun
            sl, st = np.exp(pol.x)
            opt_sl = r["sigma_a"] if model == "A" else r["sigma_g"]
            opt_st = r["sigma_u"] if model == "A" else r["sigma_nu"]
            rows.append(dict(design=start, country=r["country"], model=model, starts_agree=int(agree),
                             ll_optimizer=ll_opt, ll_grid_polished=ll_grid, gap=ll_grid - ll_opt,
                             opt_sig_level=opt_sl, opt_sig_trend=opt_st, grid_sig_level=sl, grid_sig_trend=st))
            print(rows[-1])
out = pd.DataFrame(rows)
out.to_csv(os.path.join(R.OUT, "mle_grid_check.csv"), index=False)
print(out.to_string())
print("max gap:", out["gap"].max())
