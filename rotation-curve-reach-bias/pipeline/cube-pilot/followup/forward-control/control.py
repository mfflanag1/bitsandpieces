"""Generate positive controls using BBarolo GALMOD, then call the pilot 3DFIT wrapper."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import numpy as np
import pandas as pd
from astropy.io import fits
from astropy.wcs import WCS

HERE = Path(__file__).resolve().parent
PILOT = HERE.parents[1]
sys.path.insert(0, str(PILOT/"injection"))
sys.path.insert(0, str(PILOT))
import model
import run as pilot
from spectral_check import run as fit
from observe import noise_sample, RMS_JY

def generate(truth, template, binary):
    obs = model.make_observation(template, truth, "circular")
    h = pilot.header_for(obs, template["geometry"])
    h["OBJECT"] = "positive"
    r = pilot.RADII_3D
    rn = 2*r
    table = model.PUBLISHED
    g = template["geometry"]
    x,y = WCS(h).celestial.world_to_pixel_values(g["ra"],g["dec"])
    geom = np.column_stack([r, np.interp(rn,g["radius"],g["inc"]), np.interp(rn,g["radius"],g["pa"]),
        model.rotation_speed(rn, truth, "circular"), np.interp(rn,table[:,0],table[:,8]),np.interp(rn,table[:,0],table[:,10])])
    prefix = f"input{round(100*truth)}"
    with tempfile.TemporaryDirectory() as temp:
        w = Path(temp)
        fits.writeto(w/"template.fits", obs["cube"].astype("f4"), h)
        pars = dict(FITSFILE="template.fits", OUTFOLDER="model/", THREADS=1, PLOTS="false",
            GALMOD="true", RADII="file(rings.txt,1)", INC="file(rings.txt,2)", PA="file(rings.txt,3)",
            VROT="file(rings.txt,4)", VDISP="file(rings.txt,5)", DENS="file(rings.txt,6)",
            XPOS=x, YPOS=y, VSYS=g["vsys"], Z0=0, SM="true", MASK="NONE", NORM="NONE",
            ISEED=-101, DISTANCE=8.6, LINEAR=.3, NOISERMS=0)
        settings = "".join(f"{k} {v}\n" for k,v in pars.items())
        (w/"galmod.par").write_text(settings)
        (HERE/(prefix+".par")).write_text(settings)
        for path in [w/"rings.txt", HERE/(prefix+"-rings.txt")]:
            np.savetxt(path, geom, fmt="%.8f")
        log = subprocess.run([binary,"-p","galmod.par"], cwd=w, capture_output=True,check=True)
        (HERE/(prefix+".log")).write_bytes(log.stdout+log.stderr)
        products=list((w/"model").glob("*mod_none.fits"))
        assert len(products)==1, list((w/"model").iterdir())
        raw, hh = fits.getdata(products[0], header=True)
        assert raw.shape == obs["cube"].shape
        for k in ("CRVAL3","CDELT3","BMAJ","BMIN"):
            np.testing.assert_allclose(hh[k],h[k],rtol=1e-5)
    target = np.nan_to_num(obs["cube"]).sum(axis=0).clip(min=0)
    raw = np.nan_to_num(raw).clip(min=0).astype("f8")
    scale = target.sum()/raw.sum()
    scaled = raw*scale
    mass=raw.sum(axis=0)
    keep = mass>1.e-8*mass.max()
    local = raw*np.divide(target,mass,where=keep,out=np.zeros_like(mass))[None]
    meta = dict(scale=scale, local_flux_fraction=local.sum()/target.sum(), peak_snr_ref=np.nanmax(obs["cube"])/RMS_JY,
        shape=list(raw.shape), peak_snr_axisymmetric=scaled.max()/RMS_JY, peak_snr_brightness_matched=local.max()/RMS_JY)
    return obs,h,{"axisymmetric":scaled,"brightness_matched":local},meta

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary",default="BBarolo")
    parser.add_argument("--count",type=int,default=128)
    parser.add_argument("--workers",type=int,default=3)
    args=parser.parse_args()
    template=model.prepare_template()
    inputs={q:generate(q,template,args.binary) for q in (.45,.55)}
    (HERE/"inputs.json").write_text(json.dumps({k:v[-1] for k,v in inputs.items()},indent=2)+"\n")
    def trial(seed):
        rows=[]
        n=0 if seed<0 else RMS_JY*noise_sample(inputs[.45][0], np.random.default_rng(71000+seed))
        for q,(obs,h,signals,meta) in inputs.items():
            for kind,signal in signals.items():
                with tempfile.TemporaryDirectory() as temp:
                    w=Path(temp)
                    cube=(signal+n).astype("f4")
                    fits.writeto(w/"positive.fits",cube,h)
                    fit("DDO168",args.binary,w/"rings.csv",w,w/"positive.fits",2.,pilot.RADII_3D)
                    result=pd.read_csv(w/"rings.csv")
                    mask=fits.getdata(w/"model"/"mask.fits").squeeze()>0
                    for row in result.itertuples():
                        rows.append(dict(seed=seed,truth=q,control=kind,radius=row.radius_native_arcsec,
                            speed=row.barolo_vrot_kms,dispersion=row.barolo_dispersion_kms,
                            mask_voxels=int(mask.sum()),mask_mean_snr=cube[mask].mean()/RMS_JY))
        return rows
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        rows=[row for group in pool.map(trial,range(-1,args.count)) for row in group]
    df=pd.DataFrame(rows)
    df.to_csv(HERE/"rings.csv",index=False)
    by=df.pivot(index=["seed","truth","control"],columns="radius",values="speed")
    assert set(by.columns)==set(2*pilot.RADII_3D)
    out=pd.DataFrame(dict(inner=.75*by[75]+.25*by[105],outer=by[165]))
    out["rise"]=out.outer/out.inner-1
    out.to_csv(HERE/"trials.csv")
    print(out.reset_index().query("seed>=0").groupby(["truth","control"]).agg(
        inner=("inner","median"),med=("rise","median"),strong=("rise",lambda x:sum(x>.5)),n=("rise","count")))
if __name__=="__main__":
    main()
