"""Check quadrature, Gaussian scoring, training residuals and the survey footprint."""
import json
import sys
from pathlib import Path
import numpy as np
from scipy.stats import multivariate_normal
from scipy.spatial import cKDTree
from jeans import Geometry, sky, A, G, MSTAR, D, QOBS
from fit import inputs
from simulate import coefficients, score

def check(fit):
    lo,h=inputs(False)
    xy=sky(*lo[:2])
    hs=sky(*h[:2])
    x=np.array([[25,100,250,500,1000],[0,30,0,210,0]])
    g=Geometry(x,.6,qobs=1)
    projected,_=g.project(g.star_force())
    analytic=3*np.pi/64*G*MSTAR/A/np.sqrt(1+np.sum(x*x,axis=0)/A**2)
    err=np.max(np.abs(projected.sum(axis=0)[:3]/analytic-1))
    assert err<.001
    rng=np.random.default_rng(44171)
    xs=rng.normal(size=(8,2,3))
    e=np.array([[.25,.61,.4],[.41,.39,.63]])
    cov0=np.array([[[1.,1.1,1.2],[.8,1.,.6],[.2,.1,-.13]]])
    cov1=cov0*np.array([1.3,.7,1.2])
    scores=score(xs,[coefficients(c,e) for c in [cov0,cov1]])
    def direct(c):
        v=c[0]
        return sum(multivariate_normal.logpdf(xs[:,:,i],cov=[[v[0,i]+e[0,i]**2,v[2,i]],
                     [v[2,i],v[1,i]+e[1,i]**2]]) for i in range(3))
    diff=np.max(abs(scores-(direct(cov1)-direct(cov0))))
    assert diff<1e-10
    # Strong-signal end-to-end scoring control with the real HST error pattern.
    from simulate import experiment, metrics
    class FixedCov:
        def __init__(self,sigma): self.sigma=sigma
        def sample(self,u):
            cov=np.zeros((len(u),3,len(h.T)))
            cov[:,:2,:]=self.sigma**2
            return cov,None
    ctrl=[FixedCov(5.),FixedCov(12.)]
    errs=h[2:4]*4.74047*85.8
    pr=[coefficients(f.sample([0])[0],errs) for f in ctrl]
    cal=experiment(ctrl,errs,hs,0,500,rng,pr)
    test=experiment(ctrl,errs,hs,0,1000,rng,pr)
    control=metrics(cal,test)
    assert min(control[g]['power'] for g in ['core','cusp'])>.95
    geom={}
    radius=np.hypot(*hs)
    geom['projected_radius_pc_min_median_max']=np.quantile(radius,[0,.5,1]).tolist()
    geom['median_ra_dec_error_kms']=np.median(errs,axis=1).tolist()
    geom['overlap_1arcsec']=int(sum(cKDTree(xy.T).query(hs.T)[0]<D/206265))
    vel=lo[2]; dv=lo[3]
    p=np.load(fit)['params']
    diagnostic={}
    radius=np.hypot(xy[0],xy[1]/QOBS)
    bins=np.array_split(np.argsort(radius),8)
    for gamma in (0,1):
        pg=p[p[:,0]==gamma]
        _,_,rs,b,m,c,*_=pg[np.argmax(pg[:,-2])]
        def solve(gr):
            s,_=gr.project(gr.star_force())
            dark,_=gr.project(gr.dark_force(rs,gamma))
            tot = s+m*dark
            return tot[0]+b*tot[1]
        v=solve(Geometry(xy,c))[0]
        design=np.column_stack([np.ones(len(vel)),*xy/300.])
        w=1/np.sqrt(v+dv**2)
        coef=np.linalg.lstsq(design*w[:,None],vel*w,rcond=None)[0]
        res=vel-design@coef
        h1=solve(Geometry(hs,c))
        h2=solve(Geometry(hs,c,ngrid=500,nlos=64))
        delta=np.max(abs(h1[:3]/h2[:3]-1))
        assert delta<.01
        diagnostic[str(gamma)]={'systemic_and_gradients_per_300pc':coef.tolist(),
          'max_HST_diagonal_variance_refinement_frac':delta,
          'binned_observed_to_predicted_LOS_rms':[np.sqrt(np.mean(res[i]**2)/np.mean(v[i]+dv[i]**2)) for i in bins]}
    return {'spherical_Plummer_max_fractional_variance_error':err,'Gaussian_log_score_error':diff,
        'strong_signal_control':control,'HST_design':geom,'LOS_and_quadrature_checks':diagnostic}
if __name__=='__main__':
    result=check(sys.argv[1])
    Path(sys.argv[2]).write_text(json.dumps(result,indent=2)+'\n')
