"""Noiseless GALMOD self-consistency at smaller beams: generate and fit at the same beam.

Same disk, rings, channels and fit settings as forward-control/control.py + spectral_check.run;
only BMAJ/BMIN in the header change (cube arcsec; 30 = archived case).
Usage: python galmod_beam.py --barolo PATH > galmod_beam.csv
"""
import argparse
import subprocess
import sys
import tempfile
from pathlib import Path
import numpy as np
from astropy.io import fits
from astropy.wcs import WCS

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import scan
model, pilot = scan.model, scan.pilot

def galmod_cube(template, header, binary):
    g = template["geometry"]
    r = pilot.RADII_3D
    rn = 2*r
    table = model.PUBLISHED
    x, y = WCS(header).celestial.world_to_pixel_values(g["ra"], g["dec"])
    geom = np.column_stack([r, np.interp(rn, g["radius"], g["inc"]), np.interp(rn, g["radius"], g["pa"]),
                            model.rotation_speed(rn, .45, "circular"), np.interp(rn, table[:, 0], table[:, 8]),
                            np.interp(rn, table[:, 0], table[:, 10])])
    obs = model.make_observation(template, .45, "circular")
    with tempfile.TemporaryDirectory() as temp:
        w = Path(temp)
        fits.writeto(w/"template.fits", obs["cube"].astype("f4"), header)
        pars = dict(FITSFILE="template.fits", OUTFOLDER="model/", THREADS=1, PLOTS="false",
                    GALMOD="true", RADII="file(rings.txt,1)", INC="file(rings.txt,2)", PA="file(rings.txt,3)",
                    VROT="file(rings.txt,4)", VDISP="file(rings.txt,5)", DENS="file(rings.txt,6)",
                    XPOS=x, YPOS=y, VSYS=g["vsys"], Z0=0, SM="true", MASK="NONE", NORM="NONE",
                    ISEED=-101, DISTANCE=8.6, LINEAR=.3, NOISERMS=0)
        (w/"galmod.par").write_text("".join(f"{k} {v}\n" for k, v in pars.items()))
        np.savetxt(w/"rings.txt", geom, fmt="%.8f")
        subprocess.run([binary, "-p", "galmod.par"], cwd=w, capture_output=True, check=True)
        raw = fits.getdata(next((w/"model").glob("*mod_none.fits")))
    raw = np.nan_to_num(raw).clip(min=0).astype("f8")
    return raw*(np.nansum(obs["cube"])/raw.sum())

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--barolo", required=True)
    a = p.parse_args()
    template = model.prepare_template()
    obs = model.make_observation(template, .45, "circular")
    header = pilot.header_for(obs, template["geometry"])
    print("beam_cube_arcsec,config,radius_native,vrot,true_vrot")
    for beam in (30., 20., 15., 10.):
        h = header.copy()
        h["BMAJ"] = h["BMIN"] = beam/3600.
        signal = galmod_cube(template, h, a.barolo)
        scan._inputs.update(obs=obs, header=h, galmod_beam=signal)
        for config in ("base", "rings_beam"):
            for row in scan.fit_one(a.barolo, "galmod_beam", config, -1):
                tv = float(model.rotation_speed(row["radius_native"], .45, "circular"))
                print(f"{beam:g},{config},{row['radius_native']},{row['vrot']},{tv:.4f}", flush=True)

if __name__ == "__main__":
    main()
