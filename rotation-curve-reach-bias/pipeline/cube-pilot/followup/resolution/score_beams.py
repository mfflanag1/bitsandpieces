"""Score the beam comparison and check the 30" rows against the baseline injection tables.

Usage: score_beams.py RUN_DIR [RUN_DIR ...]   (trials.csv/rings.csv in each are concatenated)
Writes RUN_DIR[0]/../summary_<tag>.csv and paired_<tag>.csv (tag from --tag).
"""
import argparse
from pathlib import Path

import numpy as np
import pandas as pd

HERE = Path(__file__).resolve().parent
INJ = HERE.parents[1] / "injection"
TRUE_INNER = 35.3125
TRUE_OUTER = {.45: 51.203125, .55: 54.734375}


def check_baseline(trials, rings):
    """Every 30" trial and ring must equal the saved baseline values exactly."""
    base_t = pd.read_csv(INJ/"trials.csv")
    base_r = pd.read_csv(INJ/"rings.csv")
    t = trials[trials.beam_arcsec == 30.]
    if t.empty:
        return "no 30in rows"
    keys = ["geometry", "true_rise", "seed", "method"]
    m = t.merge(base_t, on=keys, suffixes=("", "_base"), validate="one_to_one")
    assert len(m) == len(t)
    for col in ["supported", "shared_support"]:
        assert (m[col] == m[col+"_base"]).all(), col
    for col in ["vhalf_kms", "vouter_kms", "rise"]:
        np.testing.assert_allclose(m[col].astype(float), m[col+"_base"].astype(float), rtol=1e-12, atol=0)
    r = rings[rings.beam_arcsec == 30.]
    mr = r.merge(base_r, on=keys+["radius_arcsec"], suffixes=("", "_base"), validate="one_to_one")
    assert len(mr) == len(r)
    np.testing.assert_allclose(mr.vrot_kms, mr.vrot_kms_base, rtol=1e-12, atol=0, equal_nan=True)
    spec = mr[mr.method == "3DBarolo"]
    np.testing.assert_allclose(spec.dispersion_kms, spec.dispersion_kms_base, rtol=1e-12, atol=0)
    return f"30in reproduction exact: {len(m)} trial rows, {len(mr)} ring rows"


def summarize(trials):
    rows = []
    noisy = trials[trials.seed >= 0]
    for (beam, method, truth), g in noisy.groupby(["beam_arcsec", "method", "true_rise"]):
        s = g[g.supported]
        rise = s.rise.astype(float)
        above = int((rise > .5).sum())
        q = np.percentile(rise, [16, 50, 84])*100 if len(s) else [np.nan]*3
        vin = s.vhalf_kms.astype(float)
        vout = s.vouter_kms.astype(float)
        rows.append(dict(beam_arcsec=beam, method=method, true_rise=truth, attempted=len(g),
                         own_supported=int(g.own_support.sum()), supported_joint=len(s),
                         above_50=above,
                         false_pos_45=above if truth < .5 else "",
                         false_neg_55=(len(s)-above) if truth > .5 else "",
                         median_vin_kms=vin.median(), median_vin_err_kms=(vin-TRUE_INNER).median(),
                         p16_vin_kms=vin.quantile(.16), p84_vin_kms=vin.quantile(.84),
                         median_vout_kms=vout.median(), median_vout_err_kms=(vout-TRUE_OUTER[truth]).median(),
                         p16_rise_pct=q[0], median_rise_pct=q[1], p84_rise_pct=q[2],
                         median_abs_err_pp=100*(rise-truth).abs().median()))
    return pd.DataFrame(rows)


def paired(trials):
    """Within each beam/method/seed pair 45% vs 55% inputs (same noise draw)."""
    rows = []
    noisy = trials[(trials.seed >= 0) & trials.supported]
    for (beam, method), g in noisy.groupby(["beam_arcsec", "method"]):
        p = g.pivot(index="seed", columns="true_rise", values="rise").astype(float).dropna()
        a, b = p[.45], p[.55]
        d = 100*(b-a)
        rows.append(dict(beam_arcsec=beam, method=method, pairs=len(p),
                         correct_sides=int(((a <= .5) & (b > .5)).sum()),
                         both_above=int(((a > .5) & (b > .5)).sum()),
                         both_below=int(((a <= .5) & (b <= .5)).sum()),
                         inverted=int(((a > .5) & (b <= .5)).sum()),
                         ordered=int((d > 0).sum()), median_diff_pp=d.median()))
    return pd.DataFrame(rows)


def beam_contrast(trials):
    """Per seed, finer beam minus 30in inner speed and rise (method, input fixed)."""
    noisy = trials[(trials.seed >= 0) & trials.supported].copy()
    noisy["vhalf_kms"] = noisy.vhalf_kms.astype(float)
    noisy["rise"] = noisy.rise.astype(float)
    rows = []
    for (method, truth), g in noisy.groupby(["method", "true_rise"]):
        v = g.pivot(index="seed", columns="beam_arcsec", values="vhalf_kms")
        r = g.pivot(index="seed", columns="beam_arcsec", values="rise")
        for beam in [b for b in v.columns if b != 30.]:
            dv = (v[beam]-v[30.]).dropna()
            dr = 100*(r[beam]-r[30.]).dropna()
            rows.append(dict(method=method, true_rise=truth, beam_arcsec=beam, vs="30", pairs=len(dv),
                             median_dvin_kms=dv.median(), vin_increased=int((dv > 0).sum()),
                             median_drise_pp=dr.median(), rise_decreased=int((dr < 0).sum())))
    return pd.DataFrame(rows)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("dirs", nargs="+", type=Path)
    ap.add_argument("--tag", default="seeds0-15")
    args = ap.parse_args()
    trials = pd.concat([pd.read_csv(d/"trials.csv") for d in args.dirs], ignore_index=True)
    rings = pd.concat([pd.read_csv(d/"rings.csv") for d in args.dirs], ignore_index=True)
    assert not trials.duplicated(["beam_arcsec", "geometry", "true_rise", "seed", "method"]).any()
    print(check_baseline(trials, rings))
    use = trials.supported.astype(bool)
    trials["supported"] = use
    np.testing.assert_allclose(trials.loc[use, "rise"].astype(float),
                               trials.loc[use, "vouter_kms"].astype(float)/trials.loc[use, "vhalf_kms"].astype(float)-1,
                               rtol=1e-12)
    out = HERE
    s, p, c = summarize(trials), paired(trials), beam_contrast(trials)
    s.to_csv(out/f"summary_{args.tag}.csv", index=False, float_format="%.6f")
    p.to_csv(out/f"paired_{args.tag}.csv", index=False, float_format="%.6f")
    c.to_csv(out/f"beam_contrast_{args.tag}.csv", index=False, float_format="%.6f")
    pd.set_option("display.width", 250)
    pd.set_option("display.max_columns", 30)
    print(s.drop(columns=["p16_vin_kms", "p84_vin_kms"]).round(2).to_string(index=False))
    print(p.round(2).to_string(index=False))
    print(c.round(2).to_string(index=False))
