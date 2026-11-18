"""Vary one 3DBarolo 3DFIT setting at a time on the GALMOD control and the DDO 168 injection.

Inputs are rebuilt exactly as in the archived runs (forward-control/control.py and
injection/run.py): circular 45% curve, noise = RMS_JY * noise_sample(obs, default_rng(71000+seed)),
seed -1 = noiseless. The baseline parameter set is a copy of spectral_check.run for an
external cube; each configuration overrides some keys (or the ring grid).

Usage: python scan.py --barolo PATH --configs base norm_azim ... --cubes galmod inj \
           --seeds -1 0 1 ... --out results.csv [--workers 12]
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from pathlib import Path
import subprocess
import sys
import tempfile

import numpy as np
from astropy.io import fits
from astropy.coordinates import SkyCoord
from astropy.wcs import WCS

HERE = Path(__file__).resolve().parent
PILOT = HERE.parents[1]
sys.path.insert(0, str(PILOT/"injection"))
sys.path.insert(0, str(PILOT))
sys.path.insert(0, str(PILOT/"followup"/"forward-control"))
import model
import run as pilot
from observe import noise_sample, RMS_JY
from spectral_check import TARGETS

GALAXY = "DDO168"
SCALE = 2.0                                   # native arcsec per cube arcsec
GEOM = np.loadtxt(PILOT/"reference"/"DDO168_geometry.csv", delimiter=",", skiprows=1)
BASE_RADII = pilot.RADII_3D                   # 7.5 ... 112.5 cube arcsec (30" native spacing)

def radii_grid(step):
    """Ring centres in cube arcsec: start at step/2, include 112.5 (=225" native)."""
    return np.arange(step/2, 112.5 + 1e-6, step)

# name -> (parameter overrides, ring centres in cube arcsec). None value = delete key.
CONFIGS = {
    "base":        ({}, BASE_RADII),
    "norm_azim":   ({"NORM": "AZIM"}, BASE_RADII),
    "norm_none":   ({"NORM": "NONE"}, BASE_RADII),
    "wfunc0":      ({"WFUNC": 0}, BASE_RADII),
    "wfunc1":      ({"WFUNC": 1}, BASE_RADII),
    "ftype1":      ({"FTYPE": 1}, BASE_RADII),
    "ftype4":      ({"FTYPE": 4}, BASE_RADII),
    "rings_beam":  ({}, radii_grid(30.)),     # ring width = beam (30" cube)
    "rings_q":     ({}, radii_grid(7.5)),     # ring width = beam/4
    "reverse":     ({"REVERSE": "true"}, BASE_RADII),
    "twostage":    ({"TWOSTAGE": "true"}, BASE_RADII),
    "z0_5":        ({"Z0": 5}, BASE_RADII),
    "linear_085":  ({"LINEAR": 0.85}, BASE_RADII),
    "linear_0":    ({"LINEAR": 0.0}, BASE_RADII),
    "mask_none":   ({"MASK": "NONE"}, BASE_RADII),
    "vdisp_fixed": ({"FREE": "VROT", "VDISP": "file(geometry.txt,4)"}, BASE_RADII),
    "free_inc_pa": ({"FREE": "VROT VDISP INC PA"}, BASE_RADII),
    "vrot_init_true": ({"VROT": "file(geometry.txt,5)"}, BASE_RADII),
    "centre_shift": ({"XPOS_OFFSET": 0.5, "YPOS_OFFSET": 0.5}, BASE_RADII),   # pixels
    "combo": ({"FREE": "VROT", "VDISP": "file(geometry.txt,4)", "MASK": "NONE"}, radii_grid(30.)),
}

_inputs = {}

def rotated_brightness(template, degrees):
    """DDO 168's map rotated by `degrees` in the disk plane about the centre (same R)."""
    from scipy.ndimage import map_coordinates
    native, g = template["native"], template["geometry"]
    east, north, radius = native["east_arcsec"], native["north_arcsec"], template["radius"]
    inc = np.deg2rad(np.interp(radius, g["radius"], g["inc"]))
    pa = np.deg2rad(np.interp(radius, g["radius"], g["pa"]))
    X = east*np.sin(pa) + north*np.cos(pa)
    Y = (east*np.cos(pa) - north*np.sin(pa))/np.cos(inc)
    t = np.deg2rad(-degrees)
    Xs, Ys = X*np.cos(t) - Y*np.sin(t), X*np.sin(t) + Y*np.cos(t)
    major, minor = Xs, Ys*np.cos(inc)
    es, ns = major*np.sin(pa) + minor*np.cos(pa), major*np.cos(pa) - minor*np.sin(pa)
    col = (es - east[0, 0])/(east[0, 1] - east[0, 0])
    row = (ns - north[0, 0])/(north[1, 0] - north[0, 0])
    return map_coordinates(np.nan_to_num(template["brightness"]), [row, col], order=1, cval=0.)

def build_inputs(binary):
    """Noise-free signals and the common header/noise reference (circular 45%)."""
    template = model.prepare_template()
    import control
    obs, header, signals, _meta = control.generate(.45, template, binary)
    # obs is the circular 45% DDO 168 injection (model.make_observation); header is the
    # pilot survey header used by both archived runs (only OBJECT differs there).
    _inputs.update(obs=obs, header=header, galmod=signals["axisymmetric"],
                   galmod_bm=signals["brightness_matched"], inj=obs["cube"])
    obs55, _, signals55, _ = control.generate(.55, template, binary)
    _inputs.update(galmod55=signals55["axisymmetric"], inj55=obs55["cube"])
    # Same analytic generator as the injection, with the brightness replaced by
    # (a) the published face-on surface-density profile (as GALMOD's DENS), truncated
    #     at GALMOD's outer edge, (b) the azimuthal average of DDO 168's own map, or
    # (c) DDO 168's map rotated in the disk plane by 90 or 180 degrees.
    radius = template["radius"]
    total = np.nansum(obs["cube"])
    profile = np.interp(radius, model.PUBLISHED[:, 0], model.PUBLISHED[:, 10]) * (radius <= 240.)
    edges = np.arange(0., radius.max()+5., 5.)
    which = np.digitize(radius, edges)
    flat = np.nan_to_num(template["brightness"]).ravel()
    means = np.bincount(which.ravel(), flat, minlength=len(edges)+1) / np.maximum(
        np.bincount(which.ravel(), minlength=len(edges)+1), 1)
    variants = {"ana_axi": profile, "ana_azavg": means[which],
                "ana_rot90": rotated_brightness(template, 90.),
                "ana_rot180": rotated_brightness(template, 180.),
                "ana_rot0": rotated_brightness(template, 0.)}      # interpolation check
    for name, brightness in variants.items():
        cube = model.make_observation(dict(template, brightness=brightness), .45, "circular")["cube"]
        _inputs[name] = cube * (total/np.nansum(cube))

def rise_of(cube_name):
    return .55 if cube_name.endswith("55") else .45

def parameters(cube, work, radii, overrides, rise=.45):
    h = fits.getheader(cube)
    x, y = WCS(h).celestial.world_to_pixel(SkyCoord(*TARGETS[GALAXY][:2], frame="icrs"))
    rn = radii*SCALE
    truth_v = model.rotation_speed(rn, rise, "circular")
    truth_d = np.interp(rn, model.PUBLISHED[:, 0], model.PUBLISHED[:, 8])
    np.savetxt(work/"geometry.txt", np.column_stack([radii, np.interp(rn, GEOM[:, 0], GEOM[:, 1]),
               np.interp(rn, GEOM[:, 0], GEOM[:, 2]), truth_d, truth_v]), fmt="%.7f")
    pars = {
        "FITSFILE": cube, "OUTFOLDER": str(work/"model")+"/", "THREADS": 1, "PLOTS": "false",
        "3DFIT": "true", "RADII": "file(geometry.txt,1)", "INC": "file(geometry.txt,2)",
        "PA": "file(geometry.txt,3)", "XPOS": x, "YPOS": y, "VSYS": TARGETS[GALAXY][2],
        "VROT": 38, "VDISP": 8, "FREE": "VROT VDISP", "NORM": "LOCAL", "MASK": "SEARCH",
        "TWOSTAGE": "false", "Z0": 0, "WFUNC": 2, "FTYPE": 2, "FLAGERRORS": "false",
        "BADOUT": "false", "ISEED": -17, "DISTANCE": 4.3*SCALE, "LINEAR": 0.3,
    }
    overrides = dict(overrides)
    x = x + overrides.pop("XPOS_OFFSET", 0.)
    y = y + overrides.pop("YPOS_OFFSET", 0.)
    pars["XPOS"], pars["YPOS"] = x, y
    for k, v in overrides.items():
        if v is None:
            pars.pop(k, None)
        else:
            pars[k] = v
    return pars

def fit_one(binary, cube_name, config, seed):
    overrides, radii = CONFIGS[config]
    signal = _inputs[cube_name]
    header = _inputs["header"]
    noise = 0. if seed < 0 else RMS_JY*noise_sample(_inputs["obs"], np.random.default_rng(71000+seed))
    data = (signal + noise).astype("f4")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        fits.writeto(work/"cube.fits", data, header)
        pars = parameters(work/"cube.fits", work, np.asarray(radii), overrides, rise_of(cube_name))
        (work/"fit.par").write_text("".join(f"{k} {v}\n" for k, v in pars.items()))
        with (work/"fit.log").open("w") as log:
            subprocess.run([binary, "-p", "fit.par"], cwd=work, stdout=log, stderr=subprocess.STDOUT, check=True)
        out = work/"model"/"rings_final1.txt"
        if not out.exists():
            return [dict(cube=cube_name, config=config, seed=seed, radius_native=np.nan, vrot=np.nan,
                         vdisp=np.nan, inc=np.nan, pa=np.nan)]
        rows = np.loadtxt(out, ndmin=2)
        # rings_final columns: RAD(kpc) RAD(arcs) VROT DISP INC PA ...
        return [dict(cube=cube_name, config=config, seed=seed, radius_native=round(r[1]*SCALE, 4),
                     vrot=r[2], vdisp=r[3], inc=r[4], pa=r[5]) for r in rows]

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--barolo", required=True)
    p.add_argument("--configs", nargs="+", default=list(CONFIGS))
    p.add_argument("--cubes", nargs="+", default=["galmod", "inj"])
    p.add_argument("--seeds", nargs="+", type=int, default=[-1]+list(range(16)))
    p.add_argument("--workers", type=int, default=12)
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    build_inputs(a.barolo)
    jobs = [(c, k, s) for k in a.configs for c in a.cubes for s in a.seeds]
    rows = []
    with ThreadPoolExecutor(max_workers=a.workers) as pool:
        for i, r in enumerate(pool.map(lambda j: fit_one(a.barolo, *j), jobs)):
            rows.extend(r)
            if (i+1) % 50 == 0:
                print(f"{i+1}/{len(jobs)} fits", flush=True)
    a.out.parent.mkdir(parents=True, exist_ok=True)
    with a.out.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)

if __name__ == "__main__":
    main()
