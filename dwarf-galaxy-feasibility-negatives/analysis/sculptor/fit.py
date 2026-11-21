"""Fit LOS-only grid posteriors and save their projected PM covariance templates."""
from pathlib import Path
import argparse
import numpy as np
from scipy.spatial import cKDTree
from jeans import Geometry, sky, rotate_to_sky, QOBS

ROOT = Path(__file__).resolve().parent
def centers(low, high, n):
    return low+(high-low)*(np.arange(n)+0.5)/n

def inputs(combined):
    if combined:
        rows = [s for s in (ROOT/'data/los.mrt').read_text().splitlines() if s[:1].isdigit()]
        lo = np.array([[float(s[a:b]) for a,b in [(0,8),(9,18),(19,27),(28,34)]] for s in rows]).T
    else:
        lo = np.loadtxt(ROOT/'data/los.csv',delimiter=',',skiprows=1).T
    h = np.loadtxt(ROOT/'data/hst-design.csv',delimiter=',',skiprows=1).T
    return lo,h

def run(out, combined=False, fine=False, disjoint=False, max_scale=4000):
    lo,h = inputs(combined)
    los_xy, hst_xy = sky(*lo[:2]), sky(*h[:2])
    if disjoint:
        keep = cKDTree(hst_xy.T).query(los_xy.T)[0] > 85800/206265
        lo, los_xy = lo[:,keep], los_xy[:,keep]
    xy = np.hstack([los_xy,hst_xy])
    v = lo[2]-110.
    err = lo[3]
    design = np.column_stack([np.ones(len(v)), *(los_xy/300.)])
    # Marginalize over the common intercept and two gradients with flat priors.
    cross = np.array([design[:,i]*design[:,j] for i,j in zip(*np.triu_indices(3))])
    regress = np.column_stack([cross.T, design*v[:,None],v**2])
    ni,nr,nb,nm = (11,22,20,45) if fine else (8,16,15,34)
    incl = centers(0,np.sqrt((QOBS**2-0.25**2)/(1-0.25**2)),ni)
    radii = np.exp(centers(np.log(110),np.log(max_scale),nr))
    bs = np.exp(centers(np.log(0.48),np.log(2.0),nb))
    masses = np.exp(centers(np.log(.26),np.log(4.5),nm))
    params,templates = [],[]
    for c in incl:
        geom = Geometry(xy,c)
        stars, phys_s = geom.project(geom.star_force())
        for gamma in (0,1):
            for rs in radii:
                dark, phys_d = geom.project(geom.dark_force(rs,gamma))
                key = len(templates)
                xx = np.stack([stars,dark])[:,:,:,len(v):]
                templates.append(np.stack([rotate_to_sky(*val[1:]) for val in xx.reshape(4,4,-1)]))
                for b in bs:
                    svar,dvar = stars[0,0,:len(v)]+b*stars[1,0,:len(v)],dark[0,0,:len(v)]+b*dark[1,0,:len(v)]
                    variance = svar + masses[:,None]*dvar + err**2
                    ps, pd = phys_s[0]+b*phys_s[1], phys_d[0]+b*phys_d[1]
                    # Linear inequalities in halo normalization for every grid point.
                    lower = np.max(-ps[pd>0]/pd[pd>0], initial=-np.inf)
                    upper = np.min(-ps[pd<0]/pd[pd<0], initial=np.inf)
                    ok = (masses>=lower)&(masses<=upper)&(variance.min(axis=1)>0)
                    if np.any((pd==0)&(ps<0)) or not np.any(ok):continue
                    var, m = variance[ok],masses[ok]
                    stat = (1/var) @ regress
                    H = np.empty((len(m),3,3))
                    i,j = np.triu_indices(3)
                    H[:,i,j] = H[:,j,i] = stat[:,:6]
                    hvec = stat[:,6:9]
                    coeff = np.linalg.solve(H,hvec[:,:,None])[:,:,0]
                    chi = stat[:,9]-(hvec*coeff).sum(axis=1)
                    ll = -0.5*(np.log(var).sum(axis=1)+chi+np.linalg.slogdet(H)[1])
                    params.extend([[gamma, key, rs, b, mass, c, l, ch] for mass,l,ch in zip(m,ll,chi)])
    pars = np.asarray(params)
    np.savez_compressed(out, params=pars, templates=np.asarray(templates))
    print('LOS stars',len(v),'HST designs',len(h.T),'accepted grids',len(pars))
    for g in (0,1):
        p = pars[pars[:,0]==g]
        print('gamma, rs, b, mass(1e7), cos i, logL, chi2',g,p[np.argmax(p[:,-2]),2:])
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('output')
    p.add_argument('--combined',action='store_true')
    p.add_argument('--fine',action='store_true')
    p.add_argument('--disjoint',action='store_true',help='exclude spectroscopy within one arcsecond of HST positions')
    p.add_argument('--max-scale',type=float,default=4000)
    a=p.parse_args()
    run(a.output,a.combined,a.fine,a.disjoint,a.max_scale)
