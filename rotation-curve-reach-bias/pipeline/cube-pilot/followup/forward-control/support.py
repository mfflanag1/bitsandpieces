"""Apply the pilot's independent centroid radial-coverage rule to the GALMOD fits."""
import argparse
from concurrent.futures import ThreadPoolExecutor

import numpy as np
import pandas as pd
from control import HERE, generate, model, noise_sample, pilot, RMS_JY
from fit import fit_cube
from observe import connected_profile

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", default="BBarolo")
    parser.add_argument("--count", type=int, default=128)
    args=parser.parse_args()
    template=model.prepare_template()
    inputs={q:generate(q,template,args.binary) for q in (.45,.55)}
    def run(seed):
        output=[]
        n=0 if seed<0 else RMS_JY*noise_sample(inputs[.45][0],np.random.default_rng(71000+seed))
        for truth,(obs,h,signals,meta) in inputs.items():
            for kind,signal in signals.items():
                data=np.asarray(signal+n,dtype="f4")
                profile=fit_cube(data, obs["vel_kms"], obs["east_arcsec"], obs["north_arcsec"],
                                 obs["beam_fwhm_arcsec"], template["geometry"], pilot.RADII_CENTROID,RMS_JY)
                radius=profile["radius"][connected_profile(profile)]
                ok=bool(len(radius) and radius[0]<=82.5 and radius[-1]>=165.)
                output.append(dict(seed=seed,truth=truth,control=kind,support=ok,
                                   first=radius[0] if len(radius) else None,last=radius[-1] if len(radius) else None))
        return output
    with ThreadPoolExecutor(2) as pool:
        df=pd.DataFrame([r for block in pool.map(run,range(-1,args.count)) for r in block])
    df.to_csv(HERE/"support.csv",index=False)
    print(df.groupby(["truth","control"]).support.sum())
if __name__=="__main__":
    main()
