"""Score scan.py output: inner-speed error at 82.5", rise to 165", and S > 0.5 counts.

inner/outer are linear interpolations of the fitted ring speeds at 82.5" and 165" (native),
exactly the archived rule on the 30" grid (0.75 V75 + 0.25 V105). 'grid_rise' is the rise the
same interpolation gives from the TRUE speeds at the fitted ring radii, so coarse grids are
judged against what they could recover at best.
Usage: python score.py results.csv [more.csv ...] > summary.csv
"""
import sys
import warnings
from pathlib import Path
import numpy as np
import pandas as pd

# Injected circular curves. model.rotation_speed is piecewise linear with knots at the
# tabulated radii, so interpolating the shipped truth table is exact (and needs no fetched data).
TRUTH = pd.read_csv(Path(__file__).resolve().parents[2]/"injection"/"truth.csv")
TRUTH = TRUTH[TRUTH.geometry_case == "circular"]

def truth(cube):
    return .55 if cube.endswith("55") else .45

def speed(r, q):
    t = TRUTH[np.isclose(TRUTH.target_rise, q)].sort_values("radius_native_arcsec")
    return np.interp(r, t.radius_native_arcsec, t.mean_speed_kms)

def per_trial(df):
    out = []
    for (cube, config, seed), g in df.groupby(["cube", "config", "seed"]):
        g = g.dropna(subset=["vrot"]).sort_values("radius_native")
        r, v = g.radius_native.to_numpy(), g.vrot.to_numpy()
        ok = len(r) >= 2 and r[0] <= 82.5 and r[-1] >= 165 and (v > 0).all()
        inner, outer = np.interp([82.5, 165.], r, v) if ok else (np.nan, np.nan)
        q = truth(cube)
        tv = speed(r, q)
        gi, go = np.interp([82.5, 165.], r, tv) if ok else (np.nan, np.nan)
        e75 = g.vrot[np.isclose(g.radius_native, 75)] - speed(75., q)
        out.append(dict(cube=cube, config=config, seed=seed, inner=inner, outer=outer,
                        rise=outer/inner-1, grid_inner=gi, grid_rise=go/gi-1,
                        err75=float(e75.iloc[0]) if len(e75) else np.nan,
                        disp_inner=np.interp(82.5, r, g.vdisp) if ok else np.nan))
    return pd.DataFrame(out)

def summarize(t):
    rows = []
    for (cube, config), g in t.groupby(["cube", "config"], sort=False):
        TRUE_INNER, TRUE_OUTER = speed(np.array([82.5, 165.]), truth(cube))
        clean, noisy = g[g.seed == -1], g[g.seed >= 0]
        rows.append(dict(cube=cube, config=config, n=len(noisy), supported=int(noisy.rise.notna().sum()),
            clean_inner_err=round(float(clean.inner.iloc[0]-TRUE_INNER), 2) if len(clean) else np.nan,
            inner_err_median=round(float((noisy.inner-TRUE_INNER).median()), 2),
            grid_inner_err=round(float(noisy.grid_inner.iloc[0]-TRUE_INNER), 2),
            outer_err_median=round(float((noisy.outer-TRUE_OUTER).median()), 2),
            rise_median_pct=round(100*float(noisy.rise.median()), 1),
            grid_rise_pct=round(100*float(noisy.grid_rise.iloc[0]), 1),
            strong=int((noisy.rise > .5).sum()), err75_median=round(float(noisy.err75.median()), 2),
            clean_rise_pct=round(100*float(clean.rise.iloc[0]), 1) if len(clean) else np.nan))
    return pd.DataFrame(rows)

if __name__ == "__main__":
    warnings.simplefilter("ignore", RuntimeWarning)   # nanmean over rings without a 75" ring
    df = pd.concat([pd.read_csv(p) for p in sys.argv[1:]])
    s = summarize(per_trial(df))
    s.to_csv(sys.stdout, index=False)
