"""Forecast the released Draco sample, keeping measured proper motions out of all inputs."""
import argparse
import copy
import json
from pathlib import Path
import sys
import numpy as np
from scipy.spatial import cKDTree
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'sculptor'/'wide'))
sys.path.insert(0,str(ROOT.parent/'sculptor'))
from jeans import Geometry, A as REFERENCE_LENGTH, MSTAR as REFERENCE_MASS
from forecast import B,M,Family,coeff,experiment,metrics,centers

D=75800.
Q=.75
PA=np.deg2rad(89.)
A=D*np.tan(np.deg2rad(9.1/60))
STARS=4.7e5

def sky(ra,dec):
    center_ra=15*(17+20/60+16.42/3600)
    center_dec=np.deg2rad(57+55/60+6.6/3600)
    angle=np.deg2rad(ra-center_ra)
    de=np.deg2rad(dec)
    east=D*np.cos(de)*np.sin(angle)
    north=D*(np.cos(center_dec)*np.sin(de)-np.sin(center_dec)*np.cos(de)*np.cos(angle))
    return np.stack([np.sin(PA)*east+np.cos(PA)*north,-np.cos(PA)*east+np.sin(PA)*north])

def data():
    t=np.genfromtxt(ROOT/'los.csv',names=True,delimiter=',')
    h=np.genfromtxt(ROOT/'hst.csv',names=True,delimiter=',')
    xy=sky(t['ra'],t['dec'])
    hx=sky(h['ra'],h['dec'])
    dist,ix=cKDTree(xy.T).query(hx.T,k=2)
    shared=dist[:,0]<D/206265
    match=ix[shared,0]
    assert len(set(match))==len(match) and np.all(dist[shared,1]>D/206265)
    xy=np.hstack([xy,hx[:,~shared]])
    gh=np.isfinite(t['rho'])&np.isfinite(t['e_ra'])&np.isfinite(t['e_dec'])
    factor=4.74047*D/1000
    g=np.zeros((len(t),2,2))
    g[:,0,0]=(factor*t['e_ra'])**2
    g[:,1,1]=(factor*t['e_dec'])**2
    g[:,0,1]=g[:,1,0]=factor**2*t['e_ra']*t['e_dec']*t['rho']
    hnoise=np.array([np.diag([a*a,b*b])*factor**2 for a,b in zip(h['e_ra'],h['e_dec'])])
    assert np.all(np.linalg.eigvalsh(g[gh])>0)
    hst=np.r_[np.zeros(len(t),bool),np.ones(sum(~shared),bool)]
    hst[match]=True
    ph=np.zeros((len(hst),2,2))
    ph[match]=hnoise[shared]
    ph[len(t):]=hnoise[~shared]
    noise=np.concatenate([g,hnoise[~shared]])
    for i in match:
        noise[i]=np.linalg.inv(np.linalg.inv(noise[i])+np.linalg.inv(ph[i])) if gh[i] else ph[i]
    los=np.r_[np.ones(len(t),bool),np.zeros(sum(~shared),bool)]
    design=np.column_stack([np.ones(len(t)),*xy[:,los]/300])
    plane=np.linalg.lstsq(design,t['v'],rcond=None)[0]
    vel=np.r_[t['v']-design@plane,np.zeros(sum(~shared))]
    err=np.r_[t['err'],np.zeros(sum(~shared))]
    pm=hst|np.r_[gh,np.zeros(sum(~shared),bool)]
    groups=dict(measured=los,vel=vel,err=err)
    summary=dict(HST=len(h),LOS=len(t),Gaia=int(sum(gh)),HST_LOS_matches=len(match),PM_unique=int(sum(pm)),
       HST_radius_pc=np.quantile(np.linalg.norm(hx,axis=0),[0,.5,1]).tolist(),
       all_PM_radius_pc=np.quantile(np.linalg.norm(xy[:,pm],axis=0),[0,.5,1]).tolist(),
       HST_median_error_kms=[factor*np.median(h['e_ra']),factor*np.median(h['e_dec'])],
       Gaia_median_error_kms=[factor*np.median(t['e_ra'][gh]),factor*np.median(t['e_dec'][gh])])
    return xy,groups,pm,hst,noise,ph,summary

def moments(t,c):
    los,x,y,xy=t
    s=np.sqrt(1-c*c)
    xl=xy*s/c
    yl=(los-y)*s*c/(s*s-c*c)
    a,b=np.sin(PA),np.cos(PA)
    return np.stack([los,a*a*x+b*b*y-2*a*b*xy,b*b*x+a*a*y+2*a*b*xy,
                 a*b*(x-y)+(a*a-b*b)*xy,a*xl-b*yl,b*xl+a*yl])

def build(path,xy,tr):
    tensor=[]; likes=[]; params=[]
    k=REFERENCE_LENGTH/A
    los=tr['measured']
    for c in centers(0,np.sqrt((Q**2-.25**2)/(1-.25**2)),8):
        geom=Geometry(xy*k,c,qobs=Q)
        physical=copy.copy(geom)
        physical.R,physical.z=geom.R/k,geom.z/k
        def project(force):
            terms,valid=geom.project(force)
            return np.stack([moments(t,c) for t in terms]),valid
        stars,sv=project(tuple(f*k*STARS/REFERENCE_MASS for f in geom.star_force()))
        for gamma in [0,1]:
            for rs in np.exp(centers(np.log(110),np.log(4000),16)):
                dark,dv=project(tuple(f/k for f in physical.dark_force(rs,gamma)))
                params.append([gamma,c,rs])
                tensor.append(np.stack([*stars,*dark]).astype('f4'))
                ell=np.full((len(M),len(B)),-np.inf)
                for j,b in enumerate(B):
                    ds=dv[0]+b*dv[1]
                    ss=sv[0]+b*sv[1]
                    lower=np.max(-ss[ds>0]/ds[ds>0],initial=-np.inf)
                    upper=np.min(-ss[ds<0]/ds[ds<0],initial=np.inf)
                    var=stars[0,0,los]+b*stars[1,0,los]+M[:,None]*(dark[0,0,los]+b*dark[1,0,los])+tr['err'][los]**2
                    ok=(M>=lower)&(M<=upper)&(var.min(axis=1)>0)
                    ell[ok,j]=-.5*(np.log(var[ok])+tr['vel'][los]**2/var[ok]).sum(axis=1)
                likes.append(ell)
    np.savez(path,params=params,tensor0=tensor,like0=likes)

def run(args):
    xy,tr,pm,hst,noise,hnoise,summary=data()
    if args.build:build(args.fit,xy,tr)
    mask=hst if args.hst else pm
    noise=(hnoise if args.hst else noise)[mask]
    with np.load(args.fit) as f:
        fit=dict(params=f['params'],like0=f['like0'],tensor0=f['tensor0'][:,:,:,mask])
    if args.resolved:
        # A core with |d ln rho/d ln r| <= 0.5 at the median HST radius.
        p=fit['params']
        fit['like0'][(p[:,0]==0)&(p[:,2]<7*summary['HST_radius_pc'][1])]=-np.inf
    t={key:val[mask] for key,val in tr.items()}
    t['noise']=noise.transpose(1,2,0)
    fam=[Family(fit,[t],g,args.scale) for g in (0,1)]
    rng=[np.random.default_rng(seed) for seed in np.random.SeedSequence(args.seed).spawn(3)]
    models=[coeff(np.concatenate([f.draw(min(32,args.templates-i),rng[0]) for i in range(0,args.templates,32)])) for f in fam]
    cal=experiment(fam,models,args.cal,rng[1])
    test=experiment(fam,models,args.test,rng[2])
    out=dict(design=summary,HST_only=args.hst,scale=args.scale,resolved=args.resolved,seed=args.seed,
             cal_per_truth=args.cal,test_per_truth=args.test,templates=args.templates,**metrics(cal,test))
    Path(args.output).write_text(json.dumps(out,indent=2)+'\n')
    print(args.output,out['core']['power'],out['cusp']['power'])

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('fit')
    p.add_argument('output')
    p.add_argument('--build',action='store_true')
    p.add_argument('--hst',action='store_true')
    p.add_argument('--resolved',action='store_true')
    p.add_argument('--scale',type=float,default=1.)
    p.add_argument('--seed',type=int,default=918427)
    p.add_argument('--templates',type=int,default=512)
    p.add_argument('--cal',type=int,default=3000)
    p.add_argument('--test',type=int,default=4000)
    run(p.parse_args())
