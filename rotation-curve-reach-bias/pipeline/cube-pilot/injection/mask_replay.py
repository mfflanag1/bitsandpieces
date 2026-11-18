"""Fit a noiseless signal using each method's original noisy detection mask, seeds 0–15."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from pathlib import Path
import shutil
import subprocess
import tempfile

import numpy as np
from astropy.io import fits

from run import CASES, GALAXY, HERE, RADII_3D, RMS_JY, SCALE
from run import get_geometry, header_for, measure, noise_sample, spectral_fit, write_csv
from model import make_observation, prepare_template
from replay_centroid import replay as centroid_replay


def spectral_replay(thermal_signal, clean_signal, header, executable):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        noisy, clean = work/"noisy.fits", work/"clean.fits"
        fits.writeto(noisy, thermal_signal, header)
        fits.writeto(clean, clean_signal, header)
        table = work/"noisy.csv"
        spectral_fit(GALAXY, executable, table, work, noisy, SCALE, RADII_3D)
        with table.open() as f:
            profile = list(csv.DictReader(f))
        noisy_r = np.array([float(r["radius_native_arcsec"]) for r in profile])
        noisy_v = np.array([float(r["barolo_vrot_kms"]) for r in profile])
        mask = work/"model/mask.fits"
        dest = work/"cleanmodel"
        old = (work/"fit.par").read_text()
        params = []
        replacements = {"FITSFILE":str(clean), "MASK":f"file({mask})", "OUTFOLDER":f"{dest}/"}
        for line in old.splitlines():
            name = line.split()[0]
            params.append(f"{name} {replacements.pop(name)}" if name in replacements else line)
        if replacements:
            raise ValueError(f"Missing parameters: {replacements}")
        (work/"clean.par").write_text("\n".join(params)+"\n")
        with (work/"clean.log").open("w") as log:
            status = subprocess.run([executable,"-p","clean.par"], cwd=work, stdout=log, stderr=subprocess.STDOUT)
        if status.returncode or not (dest/"rings_final1.txt").exists():
            raise RuntimeError((work/"clean.log").read_text(errors="replace")[-3000:])
        fixed = np.loadtxt(dest/"rings_final1.txt", ndmin=2)
        np.testing.assert_allclose(noisy_r, RADII_3D*SCALE)
        np.testing.assert_allclose(fixed[:,1]*SCALE, RADII_3D*SCALE)
        original = fits.getdata(mask).squeeze() > 0
        restored = fits.getdata(dest/"mask.fits").squeeze() > 0
        np.testing.assert_array_equal(original, restored)
        sky_pixels = np.any(original, axis=0).sum()
        return dict(noisy=measure(noisy_r,noisy_v), clean=measure(fixed[:,1]*SCALE,fixed[:,2]),
                    mask_voxels=int(original.sum()), noisy_sky_pixels=int(sky_pixels), clean_sky_pixels=int(sky_pixels))


def main(args):
    executable = shutil.which(args.barolo)
    if not executable:
        raise FileNotFoundError(args.barolo)
    geometry = get_geometry(GALAXY)
    template = prepare_template()
    observations = {(shape,rise):make_observation(template,rise,shape) for shape,rise in CASES}
    header = header_for(observations[CASES[0]],geometry)
    def run_seed(seed):
        noise = noise_sample(observations[CASES[0]],np.random.default_rng(71000+seed))
        rows = []
        for shape,rise in CASES:
            observation = observations[shape,rise]
            clean = np.asarray(observation["cube"], dtype="f4")
            noisy = np.asarray(observation["cube"] + noise*RMS_JY, dtype="f4")
            centroid = centroid_replay(observation, noisy.copy(), clean.copy(), geometry)
            spectral = spectral_replay(noisy, clean, header, executable)
            for method, result in (("centroid",centroid),("3DBarolo",spectral)):
                row = dict(geometry=shape, true_rise=rise, seed=seed, method=method)
                for name in ("noisy", "clean"):
                    ok = result[name] is not None and centroid[name] is not None
                    vhalf, vouter, slope = result[name] if ok else ("", "", "")
                    row.update({name+"_supported":ok, name+"_vhalf_kms":vhalf, name+"_vouter_kms":vouter,
                                name+"_rise":slope})
                rows.append(row | {key:result[key] for key in ("mask_voxels","noisy_sky_pixels","clean_sky_pixels")})
        return rows
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        rows = [r for seed_rows in pool.map(run_seed,range(args.start,args.start+args.count)) for r in seed_rows]
    args.output.parent.mkdir(exist_ok=True, parents=True)
    write_csv(args.output, rows)
    print(f"Wrote {len(rows)} rows to {args.output}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--barolo", default="BBarolo")
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--count", type=int, default=16)
    parser.add_argument("--output", type=Path, default=HERE/"mask_replay.csv")
    args=parser.parse_args()
    if min(args.start,args.count-1,args.workers-1) < 0:
        parser.error("start must be nonnegative; count and workers must be positive")
    main(args)
