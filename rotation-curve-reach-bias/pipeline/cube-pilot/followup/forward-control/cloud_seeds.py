"""Refit clean axisymmetric GALMOD skies with different cloud draws and fixed fit seed."""
import csv
from pathlib import Path
import subprocess
import tempfile

import numpy as np
import pandas as pd
from astropy.io import fits
from control import HERE, PILOT, fit, pilot

BINARY = "BBarolo"
source = PILOT/"followup/inner-speed/work/circular_0.45_seed-1/trial.fits"
reference, header = fits.getdata(source,header=True)
target=np.nan_to_num(reference).sum(axis=0).clip(min=0).sum()
out=[]
for seed in [-101,-103,-107,-17]:
    with tempfile.TemporaryDirectory() as tmp:
        w=Path(tmp)
        (w/"rings.txt").write_bytes((HERE/"input45-rings.txt").read_bytes())
        par=(HERE/"input45.par").read_text().replace("FITSFILE template.fits",f"FITSFILE {source}").replace("ISEED -101",f"ISEED {seed}")
        (w/"generate.par").write_text(par)
        subprocess.run([BINARY,"-p","generate.par"],cwd=w,check=True,capture_output=True)
        signal=np.nan_to_num(fits.getdata(next((w/"model").glob("*mod_none.fits")))).clip(min=0).astype(float)
        fitted=w/"fit"
        fitted.mkdir()
        cube=fitted/"control.fits"
        header["OBJECT"]="positive"
        fits.writeto(cube,(signal*(target/signal.sum())).astype("f4"),header)
        fit("DDO168",BINARY,fitted/"rings.csv",fitted,cube,2.,pilot.RADII_3D)
        v=pd.read_csv(fitted/"rings.csv").set_index("radius_native_arcsec").barolo_vrot_kms
        inner=.75*v[75]+.25*v[105]
        out.append(dict(generator_seed=seed,fit_seed=-17,inner=inner,outer=v[165],rise_pct=100*(v[165]/inner-1)))
pd.DataFrame(out).to_csv(HERE/"cloud-seeds.csv",index=False)
print(out)
