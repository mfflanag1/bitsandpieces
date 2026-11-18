"""Check the velocity profile with a direct 3DBarolo 1.8 fit to channel intensities."""
import argparse
import csv
from pathlib import Path
import re
import subprocess
import tempfile
import warnings

import numpy as np
from astropy.io import fits
from astropy.wcs import WCS, FITSFixedWarning
from astropy.coordinates import SkyCoord


ROOT = Path(__file__).resolve().parent
TARGETS = {
    "DDO154": ("12h54m06.2s", "+27d09m02s", 375.2),
    "DDO168": ("13h14m27.9s", "+45d55m24s", 191.9),
}


def native_cube(galaxy, work, extent):
    """Crop and spatially decimate the restored cube. Native beam spans ≥3.7 output pixels."""
    ra, dec, vsys = TARGETS[galaxy]
    centre = SkyCoord(ra, dec, frame="icrs")
    with fits.open(ROOT / "data" / f"{galaxy}.fits", memmap=True) as hdus:
        h = hdus[0].header
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", FITSFixedWarning)
            sky = WCS(h).celestial
            spec = WCS(h).spectral
        cx, cy = sky.world_to_pixel(centre)
        pixel = abs(h["CDELT1"]) * 3600
        limit = int(np.ceil((extent + 45) / pixel))
        x0, y0 = int(cx) - limit, int(cy) - limit
        k = np.arange(h["NAXIS3"])
        velocities = spec.all_pix2world(k[:,None], 0)[:,0] / 1000
        keep = k[np.abs(velocities - vsys) < 90]
        zs = slice(keep[0], keep[-1] + 1)
        data = np.nan_to_num(hdus[0].data[0,zs,y0:y0+2*limit+1:2,x0:x0+2*limit+1:2])
        hh = sky.to_header()
        for axis, start in ((1, x0), (2, y0)):
            hh[f"CRPIX{axis}"] = 1 + (h[f"CRPIX{axis}"] - 1 - start)/2
            hh[f"CDELT{axis}"] = h[f"CDELT{axis}"] * 2
        # Approximate the optical velocity axis as linear only within the cropped line.
        velocity_step = (velocities[keep[-1]] - velocities[keep[0]]) / (len(keep)-1)
        approx = velocities[keep[0]] + np.arange(len(keep))*velocity_step
        assert np.max(np.abs(approx - velocities[keep])) < 0.05
        hh["CTYPE3"], hh["CUNIT3"], hh["CRPIX3"] = "VOPT", "m/s", 1.
        hh["CRVAL3"], hh["CDELT3"] = velocities[keep[0]]*1000, velocity_step*1000
        hh["WCSAXES"] = 3
        hh["SPECSYS"] = "HELIOCEN"
        hh["RESTFRQ"] = h["RESTFREQ"]
        beam_line = next(s for s in h["HISTORY"] if "CLEAN BMAJ" in s)
        for key, val in re.findall(r"(BMAJ|BMIN|BPA)=\s*([-+\d.E]+)", beam_line):
            hh[key] = float(val)
        hh["BUNIT"] = "Jy/beam"
        hh["OBJECT"] = galaxy
        out = work / "native.fits"
        fits.writeto(out, data, hh, overwrite=True)
    return out, (cx-x0)/2, (cy-y0)/2


def run(galaxy, executable, output, work, external_cube=None, scale=1, radii=None):
    source = np.loadtxt(ROOT / "reference" / (galaxy.lower() + "_onlinetab.txt"))
    geometry = np.loadtxt(ROOT / "reference" / (galaxy + "_geometry.csv"), delimiter=",", skiprows=1)
    if external_cube is None:
        cube, x, y = native_cube(galaxy, work, source[-1,0])
        rr = source[:,0]
    else:
        cube = external_cube.resolve()
        h = fits.getheader(cube)
        sky = WCS(h).celestial
        centre = SkyCoord(*TARGETS[galaxy][:2], frame="icrs")
        x, y = sky.world_to_pixel(centre)
        rr = np.asarray(radii)
    if len(rr) < 3:
        raise ValueError("At least three bracketing rings are required")
    # In mock observations, scale converts mock-sky angles to native-sky angles.
    r_native = rr * scale
    angles = np.column_stack([rr, np.interp(r_native, geometry[:,0], geometry[:,1]),
                             np.interp(r_native, geometry[:,0], geometry[:,2])])
    np.savetxt(work / "geometry.txt", angles, fmt="%.7f")
    pars = {
        "FITSFILE": cube, "OUTFOLDER": str(work / "model") + "/", "THREADS": 1, "PLOTS": "false",
        "3DFIT": "true", "RADII": "file(geometry.txt,1)", "INC": "file(geometry.txt,2)",
        "PA": "file(geometry.txt,3)", "XPOS": x, "YPOS": y, "VSYS": TARGETS[galaxy][2],
        "VROT": 38, "VDISP": 8, "FREE": "VROT VDISP", "NORM": "LOCAL", "MASK": "SEARCH",
        "TWOSTAGE": "false", "Z0": 0, "WFUNC": 2, "FTYPE": 2, "FLAGERRORS": "false",
        "BADOUT": "false", "ISEED": -17,
        "DISTANCE": (3.7 if galaxy=="DDO154" else 4.3)*scale,
    }
    if external_cube is not None:
        pars["LINEAR"] = 0.3
    (work / "fit.par").write_text("".join(f"{k} {v}\n" for k,v in pars.items()))
    with (work / "fit.log").open("w") as log:
        subprocess.run([executable, "-p", "fit.par"], cwd=work, stdout=log,
                       stderr=subprocess.STDOUT, check=True)
    model = np.loadtxt(work / "model" / "rings_final1.txt", ndmin=2)
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("w") as stream:
        writer = csv.writer(stream)
        writer.writerow(["radius_cube_arcsec","radius_native_arcsec","barolo_vrot_kms","barolo_dispersion_kms",
                         "published_native_vrot_kms","published_native_error_kms"])
        for row in model:
            radius = row[1] * scale
            vref = np.interp(radius, source[:,0], source[:,2], left=np.nan, right=np.nan)
            err = np.interp(radius, source[:,0], source[:,3], left=np.nan, right=np.nan)
            writer.writerow([row[1],radius,row[2],row[3],vref,err])
    return cube


def run_seeds(galaxy, executable, output, count, start):
    from fit import get_geometry, load_native
    from observe import export_fits, prepare_observation, PUBLISHED_RADIUS, REFERENCE_RADIUS
    geom = get_geometry(galaxy)
    obs = prepare_observation(galaxy, load_native(galaxy), geom["vsys"])
    scale = PUBLISHED_RADIUS[galaxy] / REFERENCE_RADIUS
    rings = np.arange(7.5, REFERENCE_RADIUS+1, 15)
    rows = []
    for seed in range(start,start+count):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            cube = export_fits(galaxy, obs, geom, seed, work/"trial.fits")
            ring_file = work / "profile.csv"
            run(galaxy, executable, ring_file, work, cube, scale, rings)
            mask = fits.getdata(work/"model"/"mask.fits").squeeze() > 0
            data, header = fits.getdata(cube, header=True)
            snr = np.nanmean(data[mask]) / header["RMSJY"]
            with ring_file.open() as stream:
                for row in csv.DictReader(stream):
                    rows.append(dict(seed=seed, mask_mean_voxel_snr=round(float(snr),5), **row))
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("w") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("galaxy", choices=list(TARGETS))
    parser.add_argument("--barolo", default="BBarolo")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--cube", type=Path)
    parser.add_argument("--scale", type=float, default=1.0)
    parser.add_argument("--radii", nargs="+", type=float)
    parser.add_argument("--seeds", type=int, help="fit this many mock cube realizations on the eight template rings")
    parser.add_argument("--start-seed", type=int, default=0)
    parser.add_argument("--workdir", type=Path, help="keep the fitter's log and diagnostic products here")
    args = parser.parse_args()
    if Path(args.barolo).is_file():
        args.barolo = str(Path(args.barolo).resolve())
    if args.cube and not args.radii:
        parser.error("--cube requires --radii in the coordinate system of that cube")
    if args.seeds:
        run_seeds(args.galaxy, args.barolo, args.output, args.seeds, args.start_seed)
    elif args.workdir:
        args.workdir.mkdir(exist_ok=True, parents=True)
        run(args.galaxy, args.barolo, args.output, args.workdir.resolve(), args.cube, args.scale, args.radii)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            run(args.galaxy, args.barolo, args.output, Path(tmp), args.cube, args.scale, args.radii)
