"""Blind, wider-footprint and chemistry-tagged Sculptor Jeans forecasts."""
from pathlib import Path
import argparse
import copy
import json
import sys
import numpy as np
from scipy.special import logsumexp
from scipy.spatial import cKDTree
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent))
from jeans import Geometry, A, D, PA, QOBS, sky, rotate_to_sky
from fit import centers
from simulate import metrics

def data(tagged):
    t=np.genfromtxt(ROOT/'design.csv',names=True,delimiter=',')
    h=np.loadtxt(ROOT.parent/'data/hst-design.csv',skiprows=1,delimiter=',').T
    xy=sky(t['ra'],t['dec'])
    hx=sky(*h[:2])
    distance,match=cKDTree(xy.T).query(hx.T,k=2)
    close=distance[:,0]<D/206265
    assert np.all(distance[close,1]>D/206265) and len(np.unique(match[close,0]))==sum(close)
    ix=match[close,0]
    factor=4.74047*D/1000
    g=np.zeros((len(t),2,2))
    g[:,0,0]=(t['e_ra']*factor)**2
    g[:,1,1]=(t['e_dec']*factor)**2
    g[:,0,1]=g[:,1,0]=t['corr']*t['e_ra']*t['e_dec']*factor**2
    hh=np.array([np.diag(e**2) for e in h[2:4].T*factor])
    assert np.all(np.linalg.eigvalsh(g)>0)
    ev=g.copy()
    ev[ix]=np.linalg.inv(np.linalg.inv(g[ix])+np.linalg.inv(hh[close]))
    full_xy=np.hstack([xy,hx[:,~close]])
    ev=np.concatenate([ev,hh[~close]])
    los=np.r_[t['los'],np.full(sum(~close),np.nan)]
    err=np.r_[t['e_los'],np.zeros(sum(~close))]
    trace=np.full(len(los),-1)
    good=t['feh_flag']==0
    trace[np.flatnonzero(good&(t['feh']< -1.7))]=0
    trace[np.flatnonzero(good&(t['feh']> -1.5))]=1
    groups=(('poor',trace==0,15.1),('rich',trace==1,8.6)) if tagged else (('pooled',np.ones(len(los),bool),11.12),)
    result=[]
    for name,sel,arcmin in groups:
        pos=full_xy[:,sel]
        v=los[sel]
        measured=np.isfinite(v)
        design=np.column_stack([np.ones(sum(measured)),*pos[:,measured]/300])
        plane=np.linalg.lstsq(design,v[measured],rcond=None)[0]
        residual=np.zeros(len(v))
        residual[measured]=v[measured]-design@plane
        result.append(dict(name=name,xy=pos,measured=measured,vel=residual,err=err[sel],
            noise=ev[sel].transpose(1,2,0),a=D*np.tan(np.deg2rad(arcmin/60))))
    radius=np.linalg.norm(xy,axis=0)
    summary=dict(gaia=len(t),hst=len(h.T),duplicates=int(sum(close)),gaia_radius_pc=np.quantile(radius,[0,.5,.95,1]).tolist(),
        median_Gaia_errors_kms=np.median(np.sqrt(g[:,[0,1],[0,1]]),axis=0).tolist(),
        reliable_metallicities=int(sum(good)),hst_reliable=int(sum(good[ix])),
        hst_chemistry_counts=[int(sum(trace[ix]==k)) for k in (0,1)],
        counts={tr['name']:len(tr['vel']) for tr in result})
    return result,summary

B=np.exp(centers(np.log(.48),np.log(2.),15))
M=np.exp(centers(np.log(.26),np.log(4.5),34))
def six(mom,c):
    los,major,minor,cross=mom
    s=np.sqrt(1-c*c)
    # Invert the sky-projection rotation of the cylindrical velocity tensor.
    ml=s/c*cross
    nl=s*c/(s*s-c*c)*(los-minor)
    return np.stack([los,*rotate_to_sky(major,minor,cross),np.sin(PA)*ml-np.cos(PA)*nl,np.cos(PA)*ml+np.sin(PA)*nl])

def build(groups,path):
    incl=centers(0,np.sqrt((QOBS**2-.25**2)/(1-.25**2)),8)
    rslist=np.exp(centers(np.log(110),np.log(4000),16))
    out={}
    for n,tr in enumerate(groups):
        like=[]; tensor=[]; pars=[]
        k=A/tr['a']
        for c in incl:
            tracer=Geometry(tr['xy']*k,c)
            physical=copy.copy(tracer)
            physical.R,physical.z=tracer.R/k,tracer.z/k
            def project(force):
                terms,valid=tracer.project(tuple(f/k for f in force))
                return np.stack([six(t,c) for t in terms]),valid
            star,sv=project(physical.star_force())
            for gamma in (0,1):
                for rs in rslist:
                    dark,dv=project(physical.dark_force(rs,gamma))
                    pars.append((gamma,c,rs))
                    tensor.append(np.stack([*star,*dark]).astype('f4'))
                    ell=np.full((len(M),len(B)),-np.inf)
                    use=tr['measured']
                    for j,b in enumerate(B):
                        s0=sv[0]+b*sv[1]; d0=dv[0]+b*dv[1]
                        low=np.max(-s0[d0>0]/d0[d0>0],initial=-np.inf)
                        high=np.min(-s0[d0<0]/d0[d0<0],initial=np.inf)
                        var=(star[0,0,use]+b*star[1,0,use]+M[:,None]*(dark[0,0,use]+b*dark[1,0,use])+tr['err'][use]**2)
                        ok=(M>=low)&(M<=high)&(var.min(axis=1)>0)
                        ell[ok,j]=-.5*(np.log(var[ok])+tr['vel'][use]**2/var[ok]).sum(axis=1)
                    like.append(ell)
        out['tensor'+str(n)]=np.stack(tensor)
        out['like'+str(n)]=np.stack(like)
        out['params']=np.asarray(pars)
    np.savez(path,**out)

class Family:
    def __init__(self,fit,groups,gamma,noise_scale):
        self.groups=groups
        self.tensor=[fit['tensor'+str(i)] for i in range(len(groups))]
        self.like=[fit['like'+str(i)] for i in range(len(groups))]
        joint=sum(logsumexp(l,axis=-1) for l in self.like)
        joint[fit['params'][:,0]!=gamma]=-np.inf
        self.prob=np.exp(joint-logsumexp(joint)).ravel()
        self.noise_scale=noise_scale
    def draw(self,n,rng):
        flat=rng.choice(len(self.prob),size=n,p=self.prob)
        j,m=np.divmod(flat,len(M))
        blocks=[]
        for tr,basis,like in zip(self.groups,self.tensor,self.like):
            conditional=like[j,m]
            cdf=np.cumsum(np.exp(conditional-logsumexp(conditional,axis=1,keepdims=True)),axis=1)
            beta=B[np.minimum((rng.random(n)[:,None]>cdf).sum(axis=1),len(B)-1),None,None]
            t=basis[j].astype(float)
            los,ra,de,cross,rl,dl=(t[:,0]+beta*t[:,1]+M[m,None,None]*(t[:,2]+beta*t[:,3])).transpose(1,0,2)
            inv=tr['measured']/(los+tr['err']**2)
            scale=self.noise_scale**2
            blocks.append(np.stack([rl*inv*tr['vel'],dl*inv*tr['vel'],
                ra-rl**2*inv+scale*tr['noise'][0,0],de-dl**2*inv+scale*tr['noise'][1,1],
                cross-rl*dl*inv+scale*tr['noise'][0,1]],axis=1))
        return np.concatenate(blocks,axis=2)

def coeff(gauss):
    u,v,a,d,c=gauss.transpose(1,0,2)
    det=a*d-c*c
    assert np.all(det>0) and np.all(a>0)
    h=(d*u-c*v)/det
    k=(a*v-c*u)/det
    return (-.5*np.concatenate([d/det,a/det,-2*c/det],axis=1),
            np.concatenate([h,k],axis=1),-.5*(np.log(det)+u*h+v*k).sum(axis=1))

def score(catalog,models):
    x,y=catalog.transpose(1,0,2)
    stats=np.concatenate([x*x,y*y,x*y],axis=1)
    linear=np.concatenate([x,y],axis=1)
    likes=[]
    for quad,lin,base in models:
        l=linear@lin.T
        # One unknown near/far orientation for the whole galaxy.
        likes.append(logsumexp(stats@quad.T+base+np.logaddexp(l,-l)-np.log(2),axis=1)-np.log(len(base)))
    return likes[1]-likes[0]

def experiment(fams,models,count,rng):
    truth=np.repeat([0,1],count)
    rng.shuffle(truth)
    all_scores=[]
    for start in range(0,len(truth),48):
        labels=truth[start:start+48]
        cat=np.empty((len(labels),2,models[0][1].shape[1]//2))
        for g,f in enumerate(fams):
            choose=labels==g
            if not np.any(choose):continue
            u,v,a,d,c=f.draw(sum(choose),rng).transpose(1,0,2)
            z,w=rng.normal(size=(2,*a.shape))
            s=rng.choice([-1,1],size=(len(a),1))
            detpart=d-c*c/a
            assert np.all(detpart>0)
            cat[choose]=np.stack([s*u+np.sqrt(a)*z,s*v+c/np.sqrt(a)*z+np.sqrt(detpart)*w],axis=1)
        all_scores.extend(score(cat,models))
    return truth,np.array(all_scores)

def run(args):
    groups,summary=data(args.tagged)
    if args.uniform_error is not None:
        for tr in groups:
            tr['noise']=np.repeat((np.eye(2)*args.uniform_error**2)[:,:,None],len(tr['vel']),axis=2)
    if args.build:build(groups,args.fit)
    # Load the large uncompressed tensor once for sharing across families.
    with np.load(args.fit) as f: fit={k:f[k] for k in f.files}
    fams=[Family(fit,groups,g,args.error_scale) for g in (0,1)]
    streams=[np.random.default_rng(s) for s in np.random.SeedSequence(args.seed).spawn(3)]
    models=[coeff(np.concatenate([f.draw(min(32,args.templates-i),streams[0]) for i in range(0,args.templates,32)])) for f in fams]
    cal=experiment(fams,models,args.cal,streams[1])
    test=experiment(fams,models,args.test,streams[2])
    out=dict(design=summary,seed=args.seed,templates=args.templates,cal_per_family=args.cal,test_per_family=args.test,
             noise_scale=args.error_scale,**metrics(cal,test))
    if args.uniform_error is not None:out['uniform_component_error_kms']=args.uniform_error
    Path(args.output).write_text(json.dumps(out,indent=2)+'\n')
    print(args.output,out['core'],out['cusp'],flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('fit')
    p.add_argument('output')
    p.add_argument('--tagged',action='store_true')
    p.add_argument('--build',action='store_true')
    p.add_argument('--error-scale',type=float,default=1.)
    p.add_argument('--uniform-error',type=float,help='counterfactual uniform component uncertainty in km/s')
    p.add_argument('--templates',type=int,default=256)
    p.add_argument('--cal',type=int,default=2000)
    p.add_argument('--test',type=int,default=3000)
    p.add_argument('--seed',type=int,default=58213)
    run(p.parse_args())
