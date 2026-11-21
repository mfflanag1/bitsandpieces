"""Independent null calibration, coordinate checks, and per-star-error sensitivity."""
import json,sys,zipfile
from pathlib import Path
import numpy as np
from scipy.special import logsumexp
from scipy.stats import norm
from evaluate import read,sample,observe,power,ROOT
d=sample()
X=np.column_stack([np.ones(len(d)),d.x+33])
P=np.eye(len(d))-X@np.linalg.inv(X.T@X)@X.T
rng=np.random.default_rng(74219)
delta=P@(d.A-d.B).to_numpy()
u=delta/np.linalg.norm(delta)
noise=rng.normal(size=(40000,len(d)))
z=noise@u
mock=float(np.mean(z+np.linalg.norm(delta)/4>norm.ppf(.95)))
assert abs(mock-power(d,4)['A_B'])<.012
with zipfile.ZipFile(sys.argv[1]) as arch:
    t=read(arch,'Table7')
e=[]
for x in d.x:
    near=np.abs(t['phi1']-x)<1e-11
    assert sum(near)<=1
    e.append(float(t['V_ERR'][near][0]) if any(near) else np.nan)
good=np.isfinite(e)
# Keep all 17 candidates; bracket missing errors by the parent cut (0 to 10 km/s).
def varying_errors(missing):
    sig=np.hypot(2.5,np.where(good,e,missing))
    # Independent 2D integration with transposed axes and different grid spacing.
    a,b=np.meshgrid(np.arange(-250,101,.4),np.arange(-20,10.01,.2))
    y,_=observe(d,sys.argv[1])
    def score(offset):
        ll=np.zeros(a.shape)
        for i,x in enumerate(d.x):
            mu=a+b*(x+33)+offset[i]
            ll+=np.logaddexp(np.log(.8)+norm.logpdf(y[i],loc=mu,scale=sig[i]),
                             np.log(.2)+norm.logpdf(y[i],loc=0,scale=120))
        return logsumexp(ll)
    vals=[score(d[k].values) for k in ['zero','A','B']]
    return [float(np.exp(v-vals[0])) for v in vals[1:]]
out={'analytic_power_A_vs_B':power(d,4)['A_B'],'simulated_power_A_vs_B':mock,
     'simulated_type_I':float(np.mean(z>norm.ppf(.95))),
     'n_DESI_errors':int(np.sum(good)),
     'error_range_kms':[float(np.nanmin(e)),float(np.nanmax(e))],
     'A_B_likelihoods_relative_to_zero_missing_error_0':varying_errors(0),
     'A_B_likelihoods_relative_to_zero_missing_error_10':varying_errors(10)}
(ROOT/'checks.json').write_text(json.dumps(out,indent=2)+'\n')
