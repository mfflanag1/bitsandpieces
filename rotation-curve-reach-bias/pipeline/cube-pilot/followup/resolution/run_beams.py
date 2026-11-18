"""Assignment A: refit the two circular DDO 168 injections at 30, 20 and 15 arcsec apparent beams.

Baseline modules are imported read-only; nothing under cube-pilot/injection is written.
All beams below are FWHM on the apparent (compressed) sky unless labelled native.
Native-equivalent = 2 x apparent (LOCSCALE = 2).
"""
import argparse
import csv
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np
from astropy.io import fits
from scipy.signal import fftconvolve
from scipy.special import ndtr

HERE = Path(__file__).resolve().parent
PILOT = HERE.parents[1]
INJ = PILOT / "injection"
sys.path.insert(0, str(PILOT))
sys.path.insert(0, str(INJ))
import observe  # noqa: E402
from observe import (CHANNEL, MODEL_BEAM, PUBLISHED_RADIUS, REFERENCE_RADIUS, RMS_JY,  # noqa: E402
                     bin_spectra, connected_profile, cov_beam, spatial_kernel)
from fit import fit_cube, get_geometry  # noqa: E402
from spectral_check import run as spectral_fit  # noqa: E402
import model  # noqa: E402
import run as baseline_run  # noqa: E402  (read-only: header_for, measure, radii)

GALAXY = "DDO168"
SCALE = PUBLISHED_RADIUS[GALAXY] / REFERENCE_RADIUS
CASES = [("circular", .45), ("circular", .55)]
RADII_3D = baseline_run.RADII_3D            # apparent 7.5..112.5 step 15 (native 15..225)
RADII_CENTROID = baseline_run.RADII_CENTROID  # native 15..345 step 30
APERTURE = 165.


def rms_for(beam):
    """Fixed brightness temperature: Jy/beam scales with beam area."""
    return RMS_JY * (beam / MODEL_BEAM) ** 2


def prepare_observation_beam(native, vsys, beam):
    """observe.prepare_observation with MODEL_BEAM replaced by `beam` (apparent arcsec)."""
    east, north = native["east_arcsec"], native["north_arcsec"]
    beam_local = beam * PUBLISHED_RADIUS[GALAXY] / REFERENCE_RADIUS
    source_beam = native["beam_fwhm_arcsec"]
    cov = cov_beam(beam_local, beam_local, 0) - cov_beam(*source_beam)
    kernel = spatial_kernel(cov, east, north)
    spectra, velocity = bin_spectra(native["cube"], native["vel_kms"], vsys)
    step = max(1, round(beam_local / (6*abs(np.median(np.diff(east, axis=1))))))
    y0, x0 = np.unravel_index(np.argmin(east**2 + north**2), east.shape)
    sl = (slice(y0 % step, None, step), slice(x0 % step, None, step))
    result = []
    for channel in spectra:
        valid = np.isfinite(channel)
        weight = fftconvolve(valid.astype("f4"), kernel, mode="same")[sl]
        flux = fftconvolve(np.where(valid, channel, 0), kernel, mode="same")[sl]
        result.append(np.divide(flux, weight, where=weight > 0.9, out=np.full_like(flux, np.nan)))
    area_ratio = beam**2 / (source_beam[0]*source_beam[1])
    data = np.stack(result) * area_ratio
    edge = max(2, len(data)//7)
    linefree = np.concatenate([data[:edge], data[-edge:]])
    inherited = 1.4826*np.nanmedian(abs(linefree-np.nanmedian(linefree)))
    if inherited >= rms_for(beam):
        raise ValueError(f"Inherited rms exceeds requested level: {inherited}")
    return dict(cube=data, vel_kms=velocity, east_arcsec=east[sl], north_arcsec=north[sl],
                beam_fwhm_arcsec=(beam_local, beam_local, 0.0), rms=inherited, step=step)


def make_observation_beam(template, true_rise, geometry_case, beam):
    """model.make_observation with the beam-parametrized survey operator."""
    radius = template["radius"]
    approach = model.rotation_speed(radius, true_rise, geometry_case, "approaching")
    recede = model.rotation_speed(radius, true_rise, geometry_case, "receding")
    rotation = np.where(template["cos_theta"] < 0, approach, recede)
    vsys = template["geometry"]["vsys"]
    center = vsys + template["projection"] * rotation
    dispersion, brightness, native = template["dispersion"], template["brightness"], template["native"]
    lower, upper = template["lower"], template["upper"]
    cube = np.empty((len(lower), *brightness.shape), dtype=np.float32)
    for k, (lo, hi) in enumerate(zip(lower, upper)):
        fractions = ndtr((hi-center)/dispersion) - ndtr((lo-center)/dispersion)
        cube[k] = fftconvolve(brightness*fractions/(hi-lo), template["native_kernel"], mode="same")
    obs = prepare_observation_beam(dict(native, cube=cube), vsys, beam)
    obs["rms"] = 0.0
    return obs


def build_header(obs, geom, beam):
    """Apparent-sky WCS following observe.export_fits, with beam-specific keywords."""
    x = obs["east_arcsec"][0] / SCALE
    y = obs["north_arcsec"][:, 0] / SCALE
    dx, dy = np.median(np.diff(x)), np.median(np.diff(y))
    v = obs["vel_kms"] * 1000.
    nz, ny, nx = obs["cube"].shape
    h = fits.Header()
    h["SIMPLE"], h["BITPIX"], h["NAXIS"] = True, -32, 3
    h["NAXIS1"], h["NAXIS2"], h["NAXIS3"] = nx, ny, nz
    for i, (coord, unit, crval, crpix, cdelt) in enumerate([
            ("RA---TAN", "deg", geom["ra"], 1-x[0]/dx, dx/3600),
            ("DEC--TAN", "deg", geom["dec"], 1-y[0]/dy, dy/3600),
            ("VOPT", "m/s", v[0], 1., np.median(np.diff(v)))], start=1):
        for name, val in [("CTYPE", coord), ("CUNIT", unit), ("CRVAL", crval), ("CRPIX", crpix), ("CDELT", cdelt)]:
            h[f"{name}{i}"] = val
    h["BUNIT"] = "Jy/beam"
    h["SPECSYS"] = "HELIOCEN"
    h["RESTFRQ"] = 1.42040575177e9
    h["OBJECT"] = "DDO168 injection"
    h["BMAJ"] = beam/3600
    h["BMIN"] = beam/3600
    h["BPA"] = 0.0
    h["RMSJY"] = (rms_for(beam), "Target per-channel rms Jy/beam")
    h["LOCSCALE"] = (SCALE, "Native angular radius / apparent radius")
    check_header(h, obs, geom, beam)
    return h


def check_header(h, obs, geom, beam):
    nz, ny, nx = obs["cube"].shape
    assert (nz, ny, nx) == (h["NAXIS3"], h["NAXIS2"], h["NAXIS1"])
    for i, coordinate, n in [(1, obs["east_arcsec"][0], nx), (2, obs["north_arcsec"][:, 0], ny)]:
        offsets = (np.arange(n)+1-h[f"CRPIX{i}"]) * h[f"CDELT{i}"] * 3600 * SCALE
        np.testing.assert_allclose(offsets, coordinate, atol=1.e-6)
    np.testing.assert_allclose(h["CRVAL3"]/1000+(np.arange(nz)+1-h["CRPIX3"])*h["CDELT3"]/1000, obs["vel_kms"])
    np.testing.assert_allclose([h["CRVAL1"], h["CRVAL2"]], [geom["ra"], geom["dec"]])
    np.testing.assert_allclose([h["BMAJ"]*3600, h["BMIN"]*3600, h["BPA"], h["CDELT3"]/1000],
                               [beam, beam, 0., CHANNEL])
    np.testing.assert_allclose(obs["beam_fwhm_arcsec"], [SCALE*beam, SCALE*beam, 0.])


def header_report(h, obs, beam):
    pix_app = abs(h["CDELT1"])*3600
    return dict(beam_apparent_arcsec=beam, beam_native_arcsec=SCALE*beam,
                BMAJ_deg=h["BMAJ"], BMIN_deg=h["BMIN"], BPA_deg=h["BPA"],
                pixel_apparent_arcsec=pix_app, pixel_native_arcsec=pix_app*SCALE,
                pixel_x_y_apparent_arcsec=[h["CDELT1"]*3600, h["CDELT2"]*3600],
                decimation_step_native_3arcsec_pixels=obs["step"],
                pixels_per_fwhm=beam/pix_app,
                pixels_per_beam_area=np.pi/(4*np.log(2))*(beam/pix_app)**2,
                shape_zyx=list(obs["cube"].shape),
                crpix=[h["CRPIX1"], h["CRPIX2"]],
                rms_jy_beam=rms_for(beam),
                rms_K_check=rms_for(beam)*1.222e6/(1.42040575**2*beam**2))


def noise_fields(obs, seed, beam, white_pad=None):
    """Unit-variance beam-correlated noise.

    30": exactly observe.noise_sample (rng 71000+seed) -> bit-identical to the baseline.
    Finer beams: same generator seed; one white field of fixed padding `white_pad`
    is drawn per seed on the (shared) 20"/15" grid and convolved with each beam's
    kernel, so 20" and 15" use the identical white-noise draw.
    """
    rng = np.random.default_rng(71000 + seed)
    if beam == MODEL_BEAM:
        return observe.noise_sample(obs, rng)
    b = obs["beam_fwhm_arcsec"][0]
    kernel = spatial_kernel(cov_beam(b/np.sqrt(2), b/np.sqrt(2), 0), obs["east_arcsec"], obs["north_arcsec"])
    nz, ny, nx = obs["cube"].shape
    pad = kernel.shape[0]//2
    assert white_pad >= pad
    white = rng.standard_normal((nz, ny+2*white_pad, nx+2*white_pad))
    cut = white_pad - pad
    if cut:
        white = white[:, cut:-cut, cut:-cut]
    return fftconvolve(white, kernel[None], mode="valid", axes=(1, 2)) / np.sqrt((kernel**2).sum())


def noise_pad(obs):
    b = obs["beam_fwhm_arcsec"][0]
    return spatial_kernel(cov_beam(b/np.sqrt(2), b/np.sqrt(2), 0), obs["east_arcsec"], obs["north_arcsec"]).shape[0]//2


def run_trial(shape, truth, seed, beam, obs, header, geometry, thermal, barolo):
    rms = rms_for(beam)
    cube = np.asarray(obs["cube"] if seed == -1 else obs["cube"] + rms*thermal, dtype="f4")
    common = dict(beam_arcsec=beam, geometry=shape, true_rise=truth, seed=seed)
    centroid = fit_cube(cube.copy(), obs["vel_kms"], obs["east_arcsec"], obs["north_arcsec"],
                        obs["beam_fwhm_arcsec"], geometry, RADII_CENTROID, rms)
    selected = connected_profile(centroid)
    keep = np.zeros(len(centroid["radius"]), dtype=bool)
    keep[selected] = True
    measured = baseline_run.measure(centroid["radius"][selected], centroid["vrot"][selected])
    results, profiles = [], []

    def trial_row(method, estimate, rad, own, **kwargs):
        supported = measured is not None and estimate is not None
        vhalf, vouter, rise = estimate if supported else ("", "", "")
        return dict(**common, method=method, own_support=own, shared_support=measured is not None,
                    supported=supported, vhalf_kms=vhalf, vouter_kms=vouter, rise=rise,
                    first_ring_arcsec=rad[0] if len(rad) else "", last_ring_arcsec=rad[-1] if len(rad) else "",
                    **kwargs)

    results.append(trial_row("centroid", measured, centroid["radius"][selected], measured is not None))
    for i, radius in enumerate(centroid["radius"]):
        profiles.append(dict(**common, method="centroid", radius_arcsec=radius, vrot_kms=centroid["vrot"][i],
                             reliable=bool(centroid["reliable"][i]), connected=bool(keep[i]),
                             coverage=centroid["coverage"][i], nbeam=centroid["nbeam"][i]))
    with tempfile.TemporaryDirectory(dir=os.environ.get("RES_TMP")) as tmp:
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
        valid = all(np.any(np.isclose(radius_3d, r) & np.isfinite(speed_3d) & (speed_3d > 0)) for r in (75., 105., 165.))
        estimate = baseline_run.measure(radius_3d, speed_3d) if valid else None
        mask = fits.getdata(work/"model"/"mask.fits").squeeze() > 0
        own = estimate
        results.append(trial_row("3DBarolo", estimate, radius_3d, own is not None, mask_voxels=int(mask.sum()),
                                 mask_mean_voxel_snr=float(np.nanmean(cube[mask])/rms) if mask.any() else "",
                                 own_vhalf_kms=own[0] if own else "", own_vouter_kms=own[1] if own else "",
                                 own_rise=own[2] if own else ""))
        for row in rows:
            profiles.append(dict(**common, method="3DBarolo", radius_arcsec=float(row["radius_native_arcsec"]),
                                 vrot_kms=float(row["barolo_vrot_kms"]),
                                 dispersion_kms=float(row["barolo_dispersion_kms"])))
    return results, profiles


def write_csv(path, rows):
    keys = list(dict.fromkeys(key for row in rows for key in row))
    with path.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=keys, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def setup(beams):
    geom = get_geometry(GALAXY)
    template = model.prepare_template()
    meta = json.loads((INJ/"run-metadata.json").read_text())
    obs, headers, checks = {}, {}, {}
    for beam in beams:
        for shape, rise in CASES:
            o = make_observation_beam(template, rise, shape, beam)
            obs[beam, shape, rise] = o
            h = build_header(o, geom, beam)
            digest = hashlib.sha256(np.ascontiguousarray(o["cube"], dtype="<f4").tobytes()).hexdigest()
            check = dict(signal_f4_sha256=digest)
            if beam == MODEL_BEAM:
                # The 30" path must reproduce the baseline signal bit-for-bit and its pilot header.
                assert digest == meta["noiseless_signal_f4_sha256"][f"{shape}_{rise:.2f}"], "30in signal mismatch"
                ref = baseline_run.header_for(o, geom)
                for key in ("NAXIS1", "NAXIS2", "NAXIS3", "CTYPE1", "CTYPE2", "CTYPE3", "CRVAL1", "CRVAL2", "CRVAL3",
                            "CRPIX1", "CRPIX2", "CRPIX3", "CDELT1", "CDELT2", "CDELT3", "BMAJ", "BMIN", "BPA", "BUNIT"):
                    assert ref[key] == h[key] or np.isclose(ref[key], h[key], rtol=1e-12, atol=0), (key, ref[key], h[key])
                check["matches_baseline_signal_hash"] = True
                check["matches_pilot_header"] = True
                h = ref  # use the pilot header object itself for exact replay
            headers[beam, shape, rise] = h
            check.update(header_report(h, o, beam))
            # Flux conservation check across beams (Jy km/s on apparent sky).
            pix = abs(h["CDELT1"])*3600
            barea = np.pi/(4*np.log(2))*beam**2
            check["apparent_flux_jy_kms"] = float(np.nansum(o["cube"])*CHANNEL*pix**2/barea)
            checks[f"{beam:g}_{shape}_{rise:.2f}"] = check
        # Same grid and finite mask for both inputs at each beam.
        a, b = obs[(beam,) + CASES[0]], obs[(beam,) + CASES[1]]
        np.testing.assert_array_equal(np.isfinite(a["cube"]), np.isfinite(b["cube"]))
    return geom, obs, headers, checks


def main(args):
    barolo = shutil.which(args.barolo)
    beams = args.beams
    geom, obs, headers, checks = setup(beams)
    fine = [b for b in beams if b != MODEL_BEAM]
    pad = max(noise_pad(obs[(b,) + CASES[0]]) for b in fine) if fine else None
    if len(fine) > 1:
        assert len({obs[(b,) + CASES[0]]["cube"].shape for b in fine}) == 1, "finer beams need one grid to share white noise"
    if args.write_checks:
        (HERE/"setup_checks.json").write_text(json.dumps(dict(checks=checks, fine_white_noise_pad=pad), indent=2)+"\n")
    if args.checks_only:
        print(json.dumps(checks, indent=2))
        return
    jobs = [(beam, seed) for seed in ([-1] if args.control else []) + list(range(args.start, args.start+args.count))
            for beam in beams]

    def job(item):
        beam, seed = item
        ref = obs[(beam,) + CASES[0]]
        thermal = noise_fields(ref, seed, beam, pad) if seed >= 0 else None
        trials, rings = [], []
        for shape, truth in CASES:
            r, p = run_trial(shape, truth, seed, beam, obs[beam, shape, truth], headers[beam, shape, truth],
                             geom, thermal, barolo)
            trials += r
            rings += p
        return item, trials, rings

    out = args.output_dir
    out.mkdir(parents=True, exist_ok=True)
    all_trials, all_rings = [], []
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        for n, (item, t, r) in enumerate(pool.map(job, jobs), 1):
            all_trials += t
            all_rings += r
            print(f"done beam={item[0]:g} seed={item[1]} ({n}/{len(jobs)})", flush=True)
            if n % 8 == 0 or n == len(jobs):
                write_csv(out/"trials.csv", all_trials)
                write_csv(out/"rings.csv", all_rings)
    meta = dict(beams_apparent_arcsec=beams, seeds=[args.start, args.start+args.count-1], control=args.control,
                rms_rule="RMS_JY*(beam/30)^2 (fixed brightness temperature)",
                noise_rule="30in: observe.noise_sample(rng(71000+seed)) (baseline-identical). "
                           f"Finer beams: rng(71000+seed) white field with fixed pad {pad} on the shared grid, "
                           "convolved with each beam's correlation kernel (FWHM_beam/sqrt2 smoothing).",
                ring_centers_native_arcsec=dict(centroid=RADII_CENTROID.tolist(), spectral=(SCALE*RADII_3D).tolist()),
                barolo=barolo)
    (out/"run-metadata.json").write_text(json.dumps(meta, indent=2)+"\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--barolo", default="BBarolo")
    p.add_argument("--beams", nargs="+", type=float, default=[30., 20., 15.])
    p.add_argument("--start", type=int, default=0)
    p.add_argument("--count", type=int, default=16)
    p.add_argument("--control", action="store_true", help="also fit noiseless cubes (seed -1)")
    p.add_argument("--workers", type=int, default=4)
    p.add_argument("--output-dir", type=Path, default=HERE/"seeds0-15")
    p.add_argument("--checks-only", action="store_true")
    p.add_argument("--write-checks", action="store_true")
    main(p.parse_args())
