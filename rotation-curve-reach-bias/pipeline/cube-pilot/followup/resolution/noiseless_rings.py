"""Noiseless (seed -1) ring speeds at 75/105/165 native arcsec by beam and method, vs truth."""
from pathlib import Path
import pandas as pd
HERE = Path(__file__).resolve().parent
truth = pd.read_csv(HERE.parents[1]/"injection/truth.csv")
r = pd.concat([pd.read_csv(HERE/d/"rings.csv") for d in ("beam30_baseline_seeds0-127", "fine_seeds0-15")])
r = r[(r.seed == -1) & r.radius_arcsec.isin([75., 105., 165.])]
p = r.pivot_table(index=["method", "true_rise", "beam_arcsec"], columns="radius_arcsec", values="vrot_kms")
p.columns = [f"v{int(c)}" for c in p.columns]
p["v82p5"] = .75*p.v75 + .25*p.v105
p["rise_pct"] = 100*(p.v165/p.v82p5 - 1)
tc = truth[truth.geometry_case == "circular"]
for rad in (75., 105., 165.):
    p[f"true_v{int(rad)}"] = [tc[(tc.target_rise == k[1]) & (tc.radius_native_arcsec == rad)].mean_speed_kms.item() for k in p.index]
p = p.reset_index()
p.to_csv(HERE/"noiseless_rings.csv", index=False, float_format="%.4f")
print(p.round(2).to_string(index=False))
