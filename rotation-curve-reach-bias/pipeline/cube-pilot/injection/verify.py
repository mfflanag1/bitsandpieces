"""Reconstruct aperture comparisons and independently replay a chosen seed."""
import argparse
import hashlib
from pathlib import Path
import sys
import tempfile

import numpy as np
import pandas as pd
from astropy.io import fits

HERE = Path(__file__).resolve().parent
PILOT = HERE.parent


def check_tables():
    trials = pd.read_csv(HERE / "trials.csv")
    rings = pd.read_csv(HERE / "rings.csv")
    summary = pd.read_csv(HERE / "summary.csv").set_index(["geometry", "true_rise", "method"])
    keys = ["geometry", "true_rise", "seed"]
    indexed = trials.set_index(keys + ["method"])
    assert indexed.index.is_unique and len(indexed) == 129 * 4 * 2
    reconstructed = []
    split = []
    for key, group in rings.groupby(keys):
        centroid = group.loc[group.method == "centroid"].sort_values("radius_arcsec")
        spectral = group.loc[group.method == "3DBarolo"].sort_values("radius_arcsec")
        assert list(spectral.radius_arcsec) == list(range(15, 226, 30))
        good = centroid.loc[centroid.reliable == True, "radius_arcsec"].to_numpy()
        segments = np.split(good, np.flatnonzero(np.diff(good) != 30) + 1)
        choices = [r for r in segments if len(r) >= 3 and 2*r[0] <= r[-1]]
        selected = max(choices, key=lambda r:(len(r), r[-1]), default=[])
        np.testing.assert_array_equal(
            centroid.loc[centroid.connected == True, "radius_arcsec"].to_numpy(), selected)
        shared = all(r in selected for r in [75., 105., 165.])
        for method, group1 in [("centroid", centroid), ("3DBarolo", spectral)]:
            speed = group1.set_index("radius_arcsec").vrot_kms
            bracketing = speed.loc[[75, 105, 165]]
            supported = shared and (bracketing > 0).all() and np.isfinite(bracketing).all()
            saved = indexed.loc[(*key, method)]
            assert bool(saved.supported) == supported and bool(saved.shared_support) == shared
            if supported:
                inner = .75 * speed[75] + .25 * speed[105]
                outer = speed[165]
                s = outer / inner - 1
                np.testing.assert_allclose(saved[["vhalf_kms","vouter_kms","rise"]].astype(float), [inner, outer, s], rtol=1e-12)
                reconstructed.append((*key, method, s))
                if key[0] == "asymmetric" and key[2] >= 0:
                    for side, field in [("approaching","vapp_kms"),("receding","vrec_kms")]:
                        a, b, c = group1.set_index("radius_arcsec").loc[[75,105,165], field]
                        if all(np.isfinite(v) and v > 0 for v in (a,b,c)):
                            split.append((*key, method, side,c/(.75*a+.25*b)-1))
    data = pd.DataFrame(reconstructed, columns=keys+["method","S"])
    for key, group in data.query("seed >= 0").groupby(["geometry", "true_rise", "method"]):
        row = summary.loc[key]
        q = np.percentile(group.S, [16, 50, 84]) * 100
        strong = int((group.S > .5).sum())
        assert row.supported == len(group) and row.above_threshold == strong
        assert row.wrong_class == (strong if key[1] < .5 else len(group) - strong)
        np.testing.assert_allclose([row.p16_pct, row.median_pct, row.p84_pct], q, atol=1e-7)
        np.testing.assert_allclose([row.bias_pp, row.median_abs_error_pp],
                                   [q[1]-100*key[1], np.median(abs(group.S-key[1]))*100], atol=1.e-7)
    halves = pd.read_csv(HERE/"halves.csv").set_index(["geometry","true_rise","method","side"])
    parts = pd.DataFrame(split, columns=keys+["method","side","S"])
    for key, g in parts.groupby(["geometry","true_rise","method","side"]):
        item = halves.loc[key]
        target = key[1] + (.15 if key[3] == "approaching" else -.15)
        assert item.supported == len(g) and item.above_threshold == (g.S > .5).sum()
        expected = [100*target,100*np.median(g.S),100*np.median(abs(g.S-target))]
        np.testing.assert_allclose([item.true_side_pct,item.median_pct,item.median_abs_error_pp],
                                   expected, atol=1.e-7)
    paired = pd.read_csv(HERE/"paired.csv")
    comparisons = {"spectral minus centroid":("method","centroid","3DBarolo"),
                   "55% minus 45% input":("true_rise",.45,.55),
                   "asymmetric minus circular":("geometry","circular","asymmetric")}
    for row in paired.itertuples(index=False):
        grp = data[data.seed >= 0]
        key, base, alternative = comparisons[row.comparison]
        for col in ["geometry","true_rise","method"]:
            if key != col:
                grp = grp[grp[col] == getattr(row, col)]
        a = grp[grp[key] == base].set_index("seed").S
        b = grp[grp[key] == alternative].set_index("seed").S
        d = (b-a).dropna()
        assert len(d) == row.paired
        np.testing.assert_allclose(100*np.percentile(d,[16,50,84]),
                            [row.p16_diff_pp,row.median_diff_pp,row.p84_diff_pp], atol=1.e-7)
        assert (d > 0).sum() == row.positive_diff
        assert ((a.loc[d.index] <= .5) & (b.loc[d.index] > .5)).sum() == row.below_to_above
        assert ((a.loc[d.index] > .5) & (b.loc[d.index] <= .5)).sum() == row.above_to_below
    masks = pd.read_csv(HERE/"mask_replay.csv")
    for row in masks.itertuples(index=False):
        saved = indexed.loc[(row.geometry,row.true_rise,row.seed,row.method)]
        assert row.clean_supported and row.noisy_supported and saved.supported
        assert row.noisy_rise == saved.rise
        assert abs(row.clean_rise - (row.clean_vouter_kms/row.clean_vhalf_kms-1)) < 1.e-12
    assert len(masks) == 128 and not masks.duplicated(keys+["method"]).any()
    assert (masks.clean_rise > .5).all()
    print(summary[["supported","above_threshold","median_pct","noise_free_pct","median_abs_error_pp"]])


def replay(seed, executable):
    """Replay the cube and call the original pilot estimators without the run harness."""
    import json
    sys.path.insert(0, str(PILOT))
    from fit import fit_cube, get_geometry
    from model import make_observation, prepare_template
    from observe import noise_sample
    from spectral_check import run
    template = prepare_template()
    raw = pd.read_csv(HERE/"rings.csv")
    meta = json.loads((HERE/"run-metadata.json").read_text())
    h = fits.getheader(PILOT/"results"/"DDO168_seed0.fits")
    nominal_rms = h["RMSJY"]
    geometry = get_geometry("DDO168")
    sample_noise = None
    for kind in ("circular","asymmetric"):
        for true_rise in (.45, .55):
            obs = make_observation(template, true_rise, kind)
            signal = obs["cube"]
            digest = hashlib.sha256(np.asarray(signal, dtype="<f4", order="C").tobytes()).hexdigest()
            assert digest == meta["noiseless_signal_f4_sha256"][f"{kind}_{true_rise:.2f}"]
            rng = np.random.default_rng(71000 + seed)
            noise = noise_sample(obs, rng)
            if sample_noise is not None:
                np.testing.assert_array_equal(noise, sample_noise)
            sample_noise = noise
            img = (signal + noise * nominal_rms).astype("f4")
            mask = (raw.seed == seed) & (raw.geometry == kind) & (raw.true_rise == true_rise)
            centroid = raw[mask & (raw.method == "centroid")].sort_values("radius_arcsec")
            c = fit_cube(img.copy(), obs["vel_kms"], obs["east_arcsec"], obs["north_arcsec"],
                         obs["beam_fwhm_arcsec"], geometry, centroid.radius_arcsec.to_numpy(), nominal_rms)
            for field, col in [("vrot","vrot_kms"),("vapp","vapp_kms"),("vrec","vrec_kms"),("coverage","coverage")]:
                np.testing.assert_allclose(c[field], centroid[col].to_numpy(), atol=1.e-9, rtol=1.e-9, equal_nan=True)
            with tempfile.TemporaryDirectory() as tmp:
                location = Path(tmp)
                cube = location/"data.fits"
                fits.writeto(cube, img, h, checksum=True)
                dest = location/"replay.csv"
                run("DDO168", executable, dest, location, cube, scale=2., radii=np.arange(7.5,113.,15.))
                spectral = raw[mask & (raw.method == "3DBarolo")].sort_values("radius_arcsec")
                rerun = pd.read_csv(dest)
                np.testing.assert_array_equal(spectral.vrot_kms, rerun.barolo_vrot_kms)
                np.testing.assert_array_equal(spectral.dispersion_kms, rerun.barolo_dispersion_kms)
            print(f"Seed {seed}, {kind} {true_rise:.0%}: independently replayed both fitted profiles")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--barolo", help="optionally run the profile replay with this 3DBarolo binary")
    p.add_argument("--seed", type=int, default=93)
    args = p.parse_args()
    check_tables()
    if args.barolo:
        replay(args.seed, args.barolo)
