"""Fit paired circular and asymmetric DDO 168 injections at the survey resolution."""
import argparse
import csv
import hashlib
import json
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import numpy as np
from astropy.io import fits

HERE = Path(__file__).resolve().parent
PILOT = HERE.parent
sys.path.insert(0, str(PILOT))
from fit import fit_cube, get_geometry
from observe import CHANNEL, MODEL_BEAM, PUBLISHED_RADIUS, REFERENCE_RADIUS, RMS_JY
from observe import connected_profile, noise_sample
from spectral_check import run as spectral_fit

GALAXY = "DDO168"
SCALE = PUBLISHED_RADIUS[GALAXY] / REFERENCE_RADIUS
RADII_3D = np.arange(7.5, REFERENCE_RADIUS + 1, 15.)
RADII_CENTROID = np.array(json.loads((PILOT/"results/DDO168_observation.json").read_text())["searched_ring_radii"])
APERTURE = 165.
CASES = [(shape, rise) for shape in ("circular", "asymmetric") for rise in (.45, .55)]


def header_for(obs, geom):
    """Use the pilot's survey projection after checking every input grid against it."""
    h = fits.getheader(PILOT/"results/DDO168_seed0.fits").copy()
    for key in ("HISTORY", "DATASUM", "CHECKSUM"):
        if key in h:
            del h[key]
    nz, ny, nx = obs["cube"].shape
    if (nz, ny, nx) != (h["NAXIS3"], h["NAXIS2"], h["NAXIS1"]):
        raise ValueError("Injected grid shape differs from pilot survey FITS")
    for i, coordinate, n in [(1, obs["east_arcsec"][0], nx), (2, obs["north_arcsec"][:,0], ny)]:
        offsets = (np.arange(n)+1-h[f"CRPIX{i}"]) * h[f"CDELT{i}"] * 3600 * SCALE
        np.testing.assert_allclose(offsets, coordinate, atol=1.e-6)
    np.testing.assert_allclose(h["CRVAL3"]/1000+(np.arange(nz)+1-h["CRPIX3"])*h["CDELT3"]/1000, obs["vel_kms"])
    np.testing.assert_allclose([h["CRVAL1"], h["CRVAL2"]], [geom["ra"], geom["dec"]])
    np.testing.assert_allclose([h["BMAJ"]*3600, h["BMIN"]*3600, h["CDELT3"]/1000], [MODEL_BEAM, MODEL_BEAM, CHANNEL])
    np.testing.assert_allclose(obs["beam_fwhm_arcsec"], [SCALE*MODEL_BEAM, SCALE*MODEL_BEAM, 0.])
    if obs["rms"] != 0:
        raise ValueError("Injection must be noiseless before adding the common thermal field")
    h["OBJECT"] = "DDO168 injection"
    return h


def measure(radii, speed):
    if not len(radii) or radii[0] > APERTURE/2 or radii[-1] < APERTURE:
        return None
    half, outer = np.interp([APERTURE/2, APERTURE], radii, speed)
    if not (np.isfinite(half) and np.isfinite(outer) and min(half, outer) > 0):
        return None
    return float(half), float(outer), float(outer/half - 1)


def fit_spectral_sides(work, barolo):
    """Keep the whole-disk configuration and change only the fit side and output path."""
    whole = (work/"fit.par").read_text()
    halves = {}
    for side in ("A", "R"):
        destination = work/f"model-{side}"
        config = whole.replace(f"OUTFOLDER {work/'model'}/", f"OUTFOLDER {destination}/")
        if config == whole:
            raise ValueError("Unable to locate 3DBarolo output directory parameter")
        parameter_path = work/f"side-{side}.par"
        parameter_path.write_text(config+f"SIDE {side}\n")
        with (work/f"side-{side}.log").open("w") as log:
            subprocess.run([barolo, "-p", parameter_path.name], cwd=work, stdout=log, stderr=subprocess.STDOUT, check=True)
        model = np.loadtxt(destination/"rings_final1.txt", ndmin=2)
        halves[side] = {float(row[1])*SCALE:float(row[2]) for row in model}
    return halves


def run_trial(shape, truth, seed, obs, header, geometry, thermal, barolo):
    # Cast once, before either method sees a single channel.
    signal = obs["cube"]
    cube = np.asarray(signal if seed == -1 else signal + RMS_JY*thermal, dtype="f4")
    common = dict(geometry=shape, true_rise=truth, seed=seed)
    centroid = fit_cube(cube.copy(), obs["vel_kms"], obs["east_arcsec"], obs["north_arcsec"],
                        obs["beam_fwhm_arcsec"], geometry, RADII_CENTROID, RMS_JY)
    selected = connected_profile(centroid)
    keep = np.zeros(len(centroid["radius"]), dtype=bool)
    keep[selected] = True
    measured = measure(centroid["radius"][selected], centroid["vrot"][selected])
    results, profiles = [], []
    def trial_row(method, estimate, rad, **kwargs):
        supported = measured is not None and estimate is not None
        vhalf, vouter, rise = estimate if supported else ("", "", "")
        return dict(**common, method=method, shared_support=measured is not None, supported=supported,
                    vhalf_kms=vhalf, vouter_kms=vouter, rise=rise,
                    first_ring_arcsec=rad[0] if len(rad) else "", last_ring_arcsec=rad[-1] if len(rad) else "",
                    **kwargs)

    results.append(trial_row("centroid", measured, centroid["radius"][selected]))
    for i, radius in enumerate(centroid["radius"]):
        profiles.append(dict(**common, method="centroid", radius_arcsec=radius, vrot_kms=centroid["vrot"][i],
                             vapp_kms=centroid["vapp"][i], vrec_kms=centroid["vrec"][i],
                             reliable=bool(centroid["reliable"][i]), connected=bool(keep[i]),
                             coverage=centroid["coverage"][i], nbeam=centroid["nbeam"][i]))
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        path = work/"trial.fits"
        h = header.copy()
        h["INJGEOM"] = shape
        h["INJRISE"] = truth
        h["NOISESD"] = 71000+seed if seed >= 0 else -1
        fits.writeto(path, cube, h)
        output = work/"profile.csv"
        try:
            spectral_fit(GALAXY, barolo, output, work, path, SCALE, RADII_3D)
        except (FileNotFoundError, subprocess.CalledProcessError) as error:
            log = (work/"fit.log").read_text(errors="replace")[-3000:]
            raise RuntimeError(f"3DBarolo failed for {common}\n{log}") from error
        with output.open() as f:
            rows = list(csv.DictReader(f))
        radius_3d = np.array([float(row["radius_native_arcsec"]) for row in rows])
        speed_3d = np.array([float(row["barolo_vrot_kms"]) for row in rows])
        # Never interpolate across a missing output ring. Radii 75, 105 and 165 are
        # needed to estimate 82.5 and 165 arcsec on the eight fitted pilot rings.
        bracket = [75., 105., 165.]
        valid = all(np.any(np.isclose(radius_3d, r) & np.isfinite(speed_3d) & (speed_3d > 0)) for r in bracket)
        estimate = measure(radius_3d, speed_3d) if valid else None
        mask = fits.getdata(work/"model"/"mask.fits").squeeze() > 0
        results.append(trial_row("3DBarolo", estimate, radius_3d, mask_voxels=int(mask.sum()),
                                 mask_mean_voxel_snr=float(np.nanmean(cube[mask])/RMS_JY) if mask.any() else ""))
        halves = fit_spectral_sides(work, barolo) if shape == "asymmetric" else {}
        for row in rows:
            radius = float(row["radius_native_arcsec"])
            profiles.append(dict(**common, method="3DBarolo", radius_arcsec=radius,
                                 vrot_kms=float(row["barolo_vrot_kms"]), dispersion_kms=float(row["barolo_dispersion_kms"]),
                                 vapp_kms=halves.get("A", {}).get(radius, ""), vrec_kms=halves.get("R", {}).get(radius, "")))
    return results, profiles


def write_csv(path, rows):
    keys = list(dict.fromkeys(key for row in rows for key in row))
    with path.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=keys, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main(args):
    from model import make_observation, prepare_template
    barolo = shutil.which(args.barolo)
    if not barolo:
        raise FileNotFoundError(f"3DBarolo executable not found: {args.barolo}")
    geom = get_geometry(GALAXY)
    template = prepare_template()
    observations, headers, signals = {}, {}, {}
    for shape, rise in CASES:
        obs = make_observation(template, rise, shape)
        observations[shape, rise] = obs
        headers[shape, rise] = header_for(obs, geom)
        signals[f"{shape}_{rise:.2f}"] = hashlib.sha256(np.ascontiguousarray(obs["cube"], dtype="<f4").tobytes()).hexdigest()
    reference = observations[CASES[0]]
    for obs in observations.values():
        np.testing.assert_array_equal(np.isfinite(obs["cube"]), np.isfinite(reference["cube"]))
    def run_seed(seed):
        thermal = noise_sample(reference, np.random.default_rng(71000+seed)) if seed >= 0 else None
        trials, rings = [], []
        for shape, truth in CASES:
            results, profiles = run_trial(shape, truth, seed, observations[shape, truth],
                                           headers[shape, truth], geom, thermal, barolo)
            trials.extend(results)
            rings.extend(profiles)
        return trials, rings

    seeds = ([-1] if args.start == 0 or args.include_control else []) + list(range(args.start, args.start+args.count))
    if not seeds:
        raise ValueError("No seeds selected")
    all_trials, all_rings = [], []
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        for seed, (trials, rings) in zip(seeds, pool.map(run_seed, seeds)):
            all_trials.extend(trials)
            all_rings.extend(rings)
            if seed == -1 or (seed + 1) % 16 == 0:
                print(f"Completed four conditions for seed {seed}", flush=True)
    dest = args.output_dir
    dest.mkdir(parents=True, exist_ok=True)
    write_csv(dest/"trials.csv", all_trials)
    write_csv(dest/"rings.csv", all_rings)
    metadata = dict(target=GALAXY, radius_native_arcsec=APERTURE, scale=SCALE, target_rms_jy=RMS_JY,
                    asymmetric_side_fits="3DBarolo SIDE A and SIDE R; all seeds and noiseless controls",
                    geometry_cases=[s for s,r in CASES if r==.45], true_rises=[.45,.55],
                    seed_min=args.start, seed_count=args.count, noiseless_included=-1 in seeds,
                    seed_rule="numpy.default_rng(71000 + seed); identical field across all four cases and both methods",
                    noiseless_mask="No thermal field; centroid uses nominal RMS for its integrated-S/N cut; both methods retain their internal source-finding rules.",
                    support="Pilot connected centroid interval must cover 82.5 and 165 arcsec. Spectral estimates additionally require positive finite speeds on the three bracketing input rings.",
                    centroid_radii_native_arcsec=RADII_CENTROID.tolist(), spectral_radii_native_arcsec=(SCALE*RADII_3D).tolist(),
                    noiseless_signal_f4_sha256=signals, barolo_binary_sha256=digest(Path(barolo)),
                    code_sha256={str(p.relative_to(PILOT)):digest(p) for p in
                                 (PILOT/"fit.py",PILOT/"observe.py",PILOT/"spectral_check.py",HERE/"run.py",HERE/"model.py")})
    (dest/"run-metadata.json").write_text(json.dumps(metadata,indent=2)+"\n")
    print(f"Wrote {len(all_trials)} paired method rows and {len(all_rings)} ring rows to {dest}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--barolo", default="BBarolo")
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--count", type=int, default=128)
    parser.add_argument("--include-control", action="store_true", help="also fit the noiseless signals for a nonzero starting seed")
    parser.add_argument("--workers", type=int, default=min(4,os.cpu_count() or 1))
    parser.add_argument("--output-dir", type=Path, default=HERE)
    args = parser.parse_args()
    if args.start < 0 or args.count < 0 or args.workers < 1:
        parser.error("start and count must be nonnegative; workers must be positive")
    main(args)
