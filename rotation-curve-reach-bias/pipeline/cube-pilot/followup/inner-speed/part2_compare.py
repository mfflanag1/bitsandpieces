"""Check the 38 km/s control against the saved baseline and tabulate before/after inner speeds."""
import sys
from pathlib import Path
import numpy as np
import pandas as pd

HERE = Path(__file__).resolve().parent
INJ = HERE.parents[1] / "injection"
case = sys.argv[1] if len(sys.argv) > 1 else "circular_0.45"
geometry, rise = case.split("_")[0], float(case.split("_")[1])
new = pd.read_csv(HERE / f"part2_rings_{case}.csv")
base = pd.read_csv(INJ / "rings.csv")
base = base[(base.geometry == geometry) & (base.true_rise == rise) & (base.method == "3DBarolo")]
TRUE_HALF = 35.3125
true_outer = new.dropna(subset=["radius_arcsec"]).query("radius_arcsec == 165").true_vrot_kms.iloc[0]

# 1. Exact baseline reproduction of the standard 38 km/s start (file precision, all 8 rings, VROT and VDISP).
c38 = new[new.init == "init38"]
m = c38.merge(base, on=["seed", "radius_arcsec"], suffixes=("", "_saved"))
assert len(m) == len(c38) == 8 * c38.seed.nunique()
exact = (m.vrot_kms == m.vrot_kms_saved).all() and (m.dispersion_kms == m.dispersion_kms_saved).all()
print(f"init38 reproduces saved rings.csv exactly for seeds {sorted(c38.seed.unique())}: {exact}")
assert exact
# 2. Mask identity between starts.
masks = new[new.init.isin(["init38", "init_truth"])].groupby(["seed", "init"]).mask_sha256.first().unstack()
assert (masks.init38 == masks.init_truth).all()
print("search mask identical between starts for every seed: True")
chk = new[new.init == "readcheck_vrot_fixed"]
print("VROT-file read check (max |fixed output - injected| km/s):", chk.set_index("seed").vrot_kms.round(4).to_dict())

rows = []
for seed, g in new[new.init.isin(["init38", "init_truth"])].groupby("seed"):
    row = dict(seed=seed)
    for label, h in g.groupby("init"):
        v = h.set_index("radius_arcsec").vrot_kms
        tag = "38" if label == "init38" else "truth"
        row[f"v75_{tag}"], row[f"v105_{tag}"], row[f"v165_{tag}"] = v[75.], v[105.], v[165.]
        row[f"vhalf_{tag}"] = .75 * v[75.] + .25 * v[105.]
        row[f"rise_{tag}"] = v[165.] / row[f"vhalf_{tag}"] - 1
        row[f"max_ring_shift_{tag}"] = np.nan
    a = g[g.init == "init38"].set_index("radius_arcsec").vrot_kms
    b = g[g.init == "init_truth"].set_index("radius_arcsec").vrot_kms
    row["max_abs_ring_change_kms"] = float((b - a).abs().max())
    row["deficit_38_kms"] = TRUE_HALF - row["vhalf_38"]
    row["deficit_truth_kms"] = TRUE_HALF - row["vhalf_truth"]
    row["deficit_surviving_frac"] = row["deficit_truth_kms"] / row["deficit_38_kms"]
    rows.append({k: v for k, v in row.items() if not k.startswith("max_ring_shift")})
t = pd.DataFrame(rows)
t.to_csv(HERE / f"part2_before_after_{case}.csv", index=False, float_format="%.4f")
noisy = t[t.seed >= 0]
print(t.round(3).to_string(index=False))
print(f"\nnoisy seeds {noisy.seed.min()}-{noisy.seed.max()} (n={len(noisy)}) medians:")
print(noisy.median().round(4).to_string())
print(f"sum of deficits: 38-start {noisy.deficit_38_kms.sum():.3f}, truth-start {noisy.deficit_truth_kms.sum():.3f}; "
      f"aggregate surviving fraction {noisy.deficit_truth_kms.sum()/noisy.deficit_38_kms.sum():.4f}")
print("rise > 0.5: 38-start", int((noisy.rise_38 > .5).sum()), f"/{len(noisy)}, truth-start", int((noisy.rise_truth > .5).sum()), f"/{len(noisy)}")
print("true outer speed", true_outer)
