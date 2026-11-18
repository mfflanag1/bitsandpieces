"""Part 2: refit 3DBarolo on the baseline injection cubes with the initial ring speeds set to the injected curve.

The 38 km/s control calls the unmodified pilot wrapper (spectral_check.run). The truth-start fit reuses the
exact fit.par that wrapper wrote; the only changes are VROT (-> per-ring file column) and OUTFOLDER.
Nothing under cube-pilot/injection/ is written.
"""
import argparse
import csv
import hashlib
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np
import pandas as pd
from astropy.io import fits

HERE = Path(__file__).resolve().parent
PILOT = HERE.parents[1]
INJ = PILOT / "injection"
sys.path[:0] = [str(PILOT), str(INJ)]
from fit import get_geometry  # noqa: E402
from observe import RMS_JY, noise_sample  # noqa: E402
from model import make_observation, prepare_template, rotation_speed  # noqa: E402
from run import GALAXY, SCALE, RADII_3D, header_for, measure  # noqa: E402
from spectral_check import run as spectral_fit  # noqa: E402


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def read_rings(path):
    m = np.loadtxt(path, ndmin=2)
    return m[:, 1] * SCALE, m[:, 2], m[:, 3]


def fit_variant(base, name, vrot_column, free=None):
    """Clone base/fit.par changing only VROT (and FREE if requested for a diagnostic) and OUTFOLDER."""
    work = base.parent / name
    work.mkdir(exist_ok=True)
    geo = np.loadtxt(base / "geometry.txt", ndmin=2)
    np.savetxt(work / "geometry.txt", np.column_stack([geo, vrot_column]), fmt="%.7f")
    lines = (base / "fit.par").read_text().splitlines()
    out, changed = [], set()
    for line in lines:
        key = line.split(" ", 1)[0]
        if key == "VROT":
            line, _ = "VROT file(geometry.txt,4)", changed.add(key)
        elif key == "OUTFOLDER":
            line, _ = f"OUTFOLDER {work/'model'}/", changed.add(key)
        elif key == "FREE" and free is not None:
            line, _ = f"FREE {free}", changed.add(key)
        out.append(line)
    assert {"VROT", "OUTFOLDER"} <= changed
    (work / "fit.par").write_text("\n".join(out) + "\n")
    with (work / "fit.log").open("w") as log:
        subprocess.run([BAROLO, "-p", "fit.par"], cwd=work, stdout=log, stderr=subprocess.STDOUT, check=True)
    return work


def one_seed(seed):
    root = OUT / "work" / f"{CASE[0]}_{CASE[1]:.2f}_seed{seed}"
    base = root / "init38"
    base.mkdir(parents=True, exist_ok=True)
    cube = np.asarray(SIGNAL if seed == -1 else SIGNAL + RMS_JY * noise_sample(OBS, np.random.default_rng(71000 + seed)), dtype="f4")
    h = HEADER.copy()
    h["INJGEOM"], h["INJRISE"], h["NOISESD"] = CASE[0], CASE[1], 71000 + seed if seed >= 0 else -1
    path = root / "trial.fits"
    fits.writeto(path, cube, h, overwrite=True)
    spectral_fit(GALAXY, BAROLO, base / "profile.csv", base, path, SCALE, RADII_3D)
    truth_work = fit_variant(base, "init_truth", TRUE_RINGS)
    rows = []
    for label, work in (("init38", base), ("init_truth", truth_work)):
        r, v, d = read_rings(work / "model" / "rings_final1.txt")
        mask = work / "model" / "mask.fits"
        est = measure(r, v)
        for ri, vi, di in zip(r, v, d):
            rows.append(dict(geometry=CASE[0], true_rise=CASE[1], seed=seed, init=label, radius_arcsec=ri,
                             vrot_kms=vi, dispersion_kms=di, true_vrot_kms=float(np.interp(ri, RINGS_NATIVE, TRUE_RINGS)),
                             vhalf_kms=est[0] if est else np.nan, vouter_kms=est[1] if est else np.nan,
                             rise=est[2] if est else np.nan, mask_sha256=sha(mask), mask_voxels=int((fits.getdata(mask) > 0).sum())))
    if seed == 0 or seed == -1:
        # Diagnostic: confirm 3DBarolo actually read the per-ring VROT file by holding VROT fixed.
        fixed = fit_variant(base, "truth_fixed_vrot_check", TRUE_RINGS, free="VDISP")
        r, v, d = read_rings(fixed / "model" / "rings_final1.txt")
        rows.append(dict(geometry=CASE[0], true_rise=CASE[1], seed=seed, init="readcheck_vrot_fixed",
                         radius_arcsec=np.nan, vrot_kms=float(np.max(np.abs(v - TRUE_RINGS))), dispersion_kms=np.nan))
    if seed in (-1, 0):
        return rows  # keep cube, masks and model cubes for the objective diagnostic
    trial = root / "trial.fits"
    trial.unlink()  # cube is reproducible from the seed; keep files small on disk
    for work in root.iterdir():
        m = work / "model" / "mask.fits"
        if m.exists():
            m.unlink()
    return rows


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--barolo", default="BBarolo")
    p.add_argument("--geometry", default="circular")
    p.add_argument("--rise", type=float, default=0.45)
    p.add_argument("--seeds", type=int, nargs="+", default=[-1] + list(range(16)))
    p.add_argument("--workers", type=int, default=4)
    p.add_argument("--out", type=Path, help="output ring table (default part2_rings_<geometry>_<rise>.csv)")
    a = p.parse_args()
    assert a.workers <= 4
    BAROLO, OUT, CASE = a.barolo, HERE, (a.geometry, a.rise)
    geom = get_geometry(GALAXY)
    OBS = make_observation(prepare_template(), a.rise, a.geometry)
    SIGNAL = OBS["cube"]
    meta = json.loads((INJ / "run-metadata.json").read_text())
    digest = hashlib.sha256(np.ascontiguousarray(SIGNAL, dtype="<f4").tobytes()).hexdigest()
    assert digest == meta["noiseless_signal_f4_sha256"][f"{a.geometry}_{a.rise:.2f}"], "signal hash mismatch"
    HEADER = header_for(OBS, geom)
    RINGS_NATIVE = SCALE * RADII_3D
    TRUE_RINGS = rotation_speed(RINGS_NATIVE, a.rise, a.geometry, "mean")
    print("injected initial speeds:", dict(zip(RINGS_NATIVE.tolist(), np.round(TRUE_RINGS, 4).tolist())), flush=True)
    rows = []
    with ThreadPoolExecutor(max_workers=a.workers) as pool:
        for seed, r in zip(a.seeds, pool.map(one_seed, a.seeds)):
            rows.extend(r)
            print(f"seed {seed} done", flush=True)
    df = pd.DataFrame(rows)
    df.to_csv(a.out or OUT / f"part2_rings_{a.geometry}_{a.rise:.2f}.csv", index=False)
    print(f"wrote {len(df)} rows")
