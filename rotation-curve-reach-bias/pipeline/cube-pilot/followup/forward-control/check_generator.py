"""Verify GALMOD responds to beam smoothing and the supplied rotation speeds."""
from pathlib import Path
import json
import subprocess
import tempfile

import numpy as np
from scipy.ndimage import gaussian_filter
from astropy.io import fits
from control import HERE, PILOT

def main():
    source = PILOT/"followup/inner-speed/work/circular_0.45_seed-1/trial.fits"
    h = fits.getheader(source)
    c = (np.arange(h["NAXIS3"])+1-h["CRPIX3"])*h["CDELT3"]/1000+h["CRVAL3"]/1000
    binary = "BBarolo"
    base=(HERE/"input45.par").read_text().replace("FITSFILE template.fits",f"FITSFILE {source}")
    with tempfile.TemporaryDirectory() as tmp:
        w=Path(tmp)
        def gen(name, par):
            task=w/name
            task.mkdir()
            (task/"rings.txt").write_bytes((HERE/"input45-rings.txt").read_bytes())
            (task/"test.par").write_text(par)
            p=subprocess.run([binary,"-p","test.par"],cwd=task,check=True,capture_output=True)
            return fits.getdata(next((task/"model").glob("*mod_none.fits"))).astype(float)
        sm=gen("smooth",base)
        raw=gen("raw",base.replace("SM true","SM false"))
        zero=gen("zero",base.replace("VROT file(rings.txt,4)","VROT 0"))
        beam=h["BMAJ"]/abs(h["CDELT1"])/np.sqrt(8*np.log(2))
        pred=gaussian_filter(raw,(0,beam,beam),mode="constant")
        pred*=sm.sum()/pred.sum()
        width=lambda arr:float(np.sqrt(np.average((c-191.9)**2,weights=arr.sum(axis=(1,2)))))
        stats=dict(beam_sigma_pixels=beam,relative_cube_l2_after_independent_smoothing=float(np.linalg.norm(pred-sm)/np.linalg.norm(sm)),
            relative_cube_l2_unsmoothed=float(np.linalg.norm(raw*(sm.sum()/raw.sum())-sm)/np.linalg.norm(sm)),
            input_profile_rms_about_vsys_kms=width(sm), zero_rotation_profile_rms_about_vsys_kms=width(zero))
        print(stats)
        (HERE/"generator-check.json").write_text(json.dumps(stats,indent=2)+"\n")
        assert stats["relative_cube_l2_after_independent_smoothing"] < .05
        assert width(sm)>width(zero)+10
if __name__=="__main__":
    main()
