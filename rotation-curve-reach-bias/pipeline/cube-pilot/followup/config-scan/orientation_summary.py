"""Summarise orientation.py output per rotation angle, and fit the angle dependence.

For each (rise, config, angle): mean, median and noiseless inner-speed error at 82.5"
(native), median rise and the count with S > 0.5 out of the noisy draws. Then a
least-squares fit  err(a) = c0 + A1 cos(a - p1) + A2 cos(2(a - p2))  over the 16 angles.
Usage: python orientation_summary.py results/orient128.csv.gz results/orient_modes.csv \
           > results/orientation_summary.csv   (fit printed to stderr)
"""
import sys
import warnings
from pathlib import Path

import numpy as np
import pandas as pd

sys.path.insert(0, str(Path(__file__).resolve().parent))
from score import per_trial, speed, truth

def main(rings_csv, modes_csv):
    t = per_trial(pd.read_csv(rings_csv))
    t["angle_deg"] = t.cube.str.slice(3, 8).astype(float)
    modes = pd.read_csv(modes_csv)
    rows = []
    for (cube, config), g in t.groupby(["cube", "config"]):
        true_inner = float(speed(np.array([82.5]), truth(cube))[0])
        clean, noisy = g[g.seed == -1], g[g.seed >= 0]
        err = noisy.inner - true_inner
        rows.append(dict(true_rise_pct=round(100*truth(cube)), config=config,
                         angle_deg=float(g.angle_deg.iloc[0]), n=len(noisy),
                         supported=int(noisy.rise.notna().sum()),
                         inner_err_mean=round(float(err.mean()), 2),
                         inner_err_median=round(float(err.median()), 2),
                         inner_err_sd=round(float(err.std()), 2),
                         clean_inner_err=round(float(clean.inner.iloc[0]-true_inner), 2) if len(clean) else np.nan,
                         rise_median_pct=round(100*float(noisy.rise.median()), 1),
                         grid_rise_pct=round(100*float(noisy.grid_rise.iloc[0]), 1),
                         strong=int((noisy.rise > .5).sum())))
    s = pd.DataFrame(rows).merge(modes, on="angle_deg").sort_values(["true_rise_pct", "config", "angle_deg"])
    s.to_csv(sys.stdout, index=False)
    for (q, config), g in s.groupby(["true_rise_pct", "config"]):
        a = np.deg2rad(g.angle_deg.to_numpy())
        X = np.column_stack([np.ones_like(a), np.cos(a), np.sin(a), np.cos(2*a), np.sin(2*a)])
        c, *_ = np.linalg.lstsq(X, g.inner_err_mean.to_numpy(), rcond=None)
        resid = g.inner_err_mean.to_numpy() - X @ c
        A1, p1 = np.hypot(c[1], c[2]), np.rad2deg(np.arctan2(c[2], c[1])) % 360
        A2, p2 = np.hypot(c[3], c[4]), (np.rad2deg(np.arctan2(c[4], c[3]))/2) % 180
        print(f"rise {q}% {config}: mean err = {c[0]:.2f} + {A1:.2f} cos(a - {p1:.0f}) "
              f"+ {A2:.2f} cos(2(a - {p2:.0f}));  rms resid {np.sqrt((resid**2).mean()):.2f} km/s; "
              f"range {g.inner_err_mean.min():.2f} to {g.inner_err_mean.max():.2f}", file=sys.stderr)

if __name__ == "__main__":
    warnings.simplefilter("ignore", RuntimeWarning)
    main(*sys.argv[1:3])
