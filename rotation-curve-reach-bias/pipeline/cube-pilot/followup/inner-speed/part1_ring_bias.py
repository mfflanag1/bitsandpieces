"""Part 1: decompose the 3DBarolo 82.5" speed error into 75" and 105" ring contributions (saved profiles only)."""
from pathlib import Path
import numpy as np
import pandas as pd

HERE = Path(__file__).resolve().parent
INJ = HERE.parents[1] / "injection"
rings = pd.read_csv(INJ / "rings.csv")
truth = pd.read_csv(INJ / "truth.csv")
trials = pd.read_csv(INJ / "trials.csv")

def per_case(geometry, rise):
    t = truth[(truth.geometry_case == geometry) & (truth.target_rise == rise)].set_index("radius_native_arcsec").mean_speed_kms
    sel = rings[(rings.geometry == geometry) & (rings.true_rise == rise) & (rings.method == "3DBarolo")]
    v = sel.pivot(index="seed", columns="radius_arcsec", values="vrot_kms")
    out = pd.DataFrame(index=v.index)
    for r in (15., 45., 75., 105., 135., 165.):
        out[f"v{int(r)}_kms"] = v[r]
        out[f"bias{int(r)}_kms"] = v[r] - t[r]
    out["contrib75_kms"] = 0.75 * out.bias75_kms
    out["contrib105_kms"] = 0.25 * out.bias105_kms
    out["inner_err_kms"] = out.contrib75_kms + out.contrib105_kms
    out["vhalf_kms"] = 0.75 * v[75.] + 0.25 * v[105.]
    out["outer_err_kms"] = out.bias165_kms
    out["rise"] = v[165.] / out.vhalf_kms - 1
    out["rise_true_inner"] = v[165.] / t[82.5] - 1  # rise if the inner speed were exact
    # Consistency with the saved trial table.
    saved = trials[(trials.geometry == geometry) & (trials.true_rise == rise) & (trials.method == "3DBarolo")].set_index("seed")
    ok = saved.supported.astype(bool)
    np.testing.assert_allclose(out.loc[ok[ok].index, "rise"], saved.loc[ok, "rise"].astype(float), rtol=1e-12)
    np.testing.assert_allclose(t[82.5], 0.75 * t[75.] + 0.25 * t[105.], rtol=1e-12)
    out.insert(0, "true_rise", rise); out.insert(0, "geometry", geometry)
    return out.reset_index()

per_seed = per_case("circular", 0.45)
per_seed.to_csv(HERE / "part1_per_seed.csv", index=False, float_format="%.6f")
noisy = per_seed[per_seed.seed >= 0]
cols = ["bias15_kms","bias45_kms","bias75_kms", "bias105_kms", "contrib75_kms", "contrib105_kms", "inner_err_kms", "bias135_kms", "outer_err_kms", "rise", "rise_true_inner"]
summ = pd.DataFrame({"median": noisy[cols].median(), "p16": noisy[cols].quantile(.16), "p84": noisy[cols].quantile(.84),
                     "mean": noisy[cols].mean(), "noiseless_seed_-1": per_seed.set_index("seed").loc[-1, cols]})
summ.index.name = "quantity"
summ.to_csv(HERE / "part1_summary.csv", float_format="%.4f")
print(f"n noisy seeds = {len(noisy)}")
print(summ.round(3).to_string())
print("share of inner error from 75\" ring (median of ratio):", np.median(noisy.contrib75_kms / noisy.inner_err_kms).round(3))
print("seeds with rise>0.5:", (noisy.rise > .5).sum(), " if inner exact:", (noisy.rise_true_inner > .5).sum())
# Other cases for context
for g, r in [("circular", .55), ("asymmetric", .45), ("asymmetric", .55)]:
    o = per_case(g, r); o = o[o.seed >= 0]
    print(g, r, "median contrib75/105/inner/outer:", o[["contrib75_kms","contrib105_kms","inner_err_kms","outer_err_kms"]].median().round(3).tolist())
