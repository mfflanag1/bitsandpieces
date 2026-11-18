"""Tabulate GALMOD control fits after checking the eight fitted rings and survey support."""
from pathlib import Path
import numpy as np
import pandas as pd

HERE=Path(__file__).resolve().parent
rows=pd.read_csv(HERE/"rings.csv")
keys=["seed","truth","control"]
profiles=rows.pivot(index=keys, columns="radius",values="speed")
assert len(profiles)==4*129 and set(profiles.columns)==set(range(15,226,30))
assert (profiles>0).all().all()
trials=pd.read_csv(HERE/"trials.csv").set_index(keys)
np.testing.assert_allclose(trials.inner,profiles[75]*.75+profiles[105]*.25)
np.testing.assert_allclose(trials.outer,profiles[165])
trials["mask_mean_snr"]=rows.groupby(keys).mask_mean_snr.first()
trials["support"]=pd.read_csv(HERE/"support.csv").set_index(keys).support
assert trials.support.notna().all()
out=[]
for (q,kind),group in trials.reset_index().groupby(["truth","control"]):
    clean=group[group.seed==-1].iloc[0]
    noisy=group[group.seed>=0]
    joint=noisy[noisy.support]
    rec=dict(truth=q,control=kind,attempted=len(noisy),joint_support=len(joint),
        strong_spectral_only=int((noisy.rise>.5).sum()),strong_joint=int((joint.rise>.5).sum()),
        inner_kms=joint.inner.median(),outer_kms=joint.outer.median(),rise_pct=100*joint.rise.median(),
        p16_pct=100*joint.rise.quantile(.16),p84_pct=100*joint.rise.quantile(.84),
        mask_mean_snr=joint.mask_mean_snr.median(),clean_joint_support=clean.support,
        clean_inner_kms=clean.inner,clean_solver_rise_pct=100*clean.rise)
    out.append(rec)
summary=pd.DataFrame(out)
summary.to_csv(HERE/"summary.csv",index=False)
print(summary.to_string(index=False))
