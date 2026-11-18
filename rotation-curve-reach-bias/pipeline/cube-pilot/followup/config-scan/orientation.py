"""Orientation scan: DDO 168's map rotated in the disk plane every 22.5 degrees.

Same generator, noise draws (default_rng(71000+seed), seed -1 = noiseless) and 3DFIT
settings as scan.py. Cube names are rot<angle>_r45 / rot<angle>_r55 (true rise 45% / 55%);
each is rescaled to the total flux of the archived injection with the same rise.
Also writes the m = 1 and m = 2 brightness modes (45-135" native) of every rotated map.

Usage: python orientation.py --barolo PATH --configs base rings_beam --rises 45 55 \
           --seeds -1 0 ... 127 --out results/orient128.csv --modes results/orient_modes.csv
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import scan
import model

ANGLES = np.arange(0., 360., 22.5)

def modes(template, brightness):
    """m = 1, 2 amplitude (/m0) and phase (deg from receding major axis), as in m2.py."""
    native, g, R = template["native"], template["geometry"], template["radius"]
    pa = np.deg2rad(np.interp(R, g["radius"], g["pa"]))
    inc = np.deg2rad(np.interp(R, g["radius"], g["inc"]))
    east, north = native["east_arcsec"], native["north_arcsec"]
    X = east*np.sin(pa) + north*np.cos(pa)
    Y = (east*np.cos(pa) - north*np.sin(pa))/np.cos(inc)
    theta = np.arctan2(Y, X)
    s = (R >= 45) & (R < 135)
    b = np.nan_to_num(brightness)[s]
    out = {}
    for m in (1, 2):
        c = (b*np.exp(-1j*m*theta[s])).sum()/b.sum()
        out[f"m{m}_amp"], out[f"m{m}_phase_deg"] = round(abs(c), 4), round(np.rad2deg(np.angle(c))/m, 2)
    return out

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--barolo", required=True)
    p.add_argument("--configs", nargs="+", default=["base"])
    p.add_argument("--rises", nargs="+", type=int, default=[45])
    p.add_argument("--seeds", nargs="+", type=int, default=[-1]+list(range(128)))
    p.add_argument("--workers", type=int, default=12)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--modes", type=Path)
    a = p.parse_args()
    scan.build_inputs(a.barolo)              # archived header, noise reference and cubes
    template = model.prepare_template()
    totals = {45: np.nansum(scan._inputs["inj"]), 55: np.nansum(scan._inputs["inj55"])}
    names, mode_rows = [], []
    for ang in ANGLES:
        brightness = scan.rotated_brightness(template, ang)
        mode_rows.append(dict(angle_deg=ang, **modes(template, brightness)))
        for q in a.rises:
            cube = model.make_observation(dict(template, brightness=brightness), q/100, "circular")["cube"]
            name = f"rot{ang:05.1f}_r{q}"
            scan._inputs[name] = cube*(totals[q]/np.nansum(cube))
            names.append(name)
    if a.modes:
        with a.modes.open("w", newline="") as f:
            w = csv.DictWriter(f, fieldnames=list(mode_rows[0]), lineterminator="\n")
            w.writeheader()
            w.writerows(mode_rows)
    jobs = [(c, k, s) for k in a.configs for c in names for s in a.seeds]
    rows = []
    with ThreadPoolExecutor(max_workers=a.workers) as pool:
        for i, r in enumerate(pool.map(lambda j: scan.fit_one(a.barolo, *j), jobs)):
            rows.extend(r)
            if (i+1) % 200 == 0:
                print(f"{i+1}/{len(jobs)} fits", flush=True)
    a.out.parent.mkdir(parents=True, exist_ok=True)
    with a.out.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)

if __name__ == "__main__":
    main()
