"""LOS-conditioned mock catalogs; the score function has no access to injection labels."""
import argparse
import json
from pathlib import Path
import numpy as np
from scipy.special import logsumexp
from scipy.spatial import cKDTree
from fit import inputs
from jeans import sky

def covariances(rows, templates):
    # First and second factors for each gravitational source are constant and linear in b.
    t=templates[rows[:,1].astype(int)]
    b=rows[:,3,None,None]
    return t[:,0]+b*t[:,1]+rows[:,4,None,None]*(t[:,2]+b*t[:,3])

class Family:
    def __init__(self, rows, templates):
        self.rows=rows
        self.templates=templates
        self.prob=np.exp(rows[:,-2]-logsumexp(rows[:,-2]))
        self.cdf=np.cumsum(self.prob)
        self.cdf[-1]=1.

    def sample(self, u):
        r=self.rows[np.searchsorted(self.cdf,u)]
        return covariances(r,self.templates),r

def coefficients(cov, error):
    a,d,c=cov.transpose(1,0,2)
    a,d=a+error[0]**2,d+error[1]**2
    det=a*d-c*c
    assert np.all(det>0)
    # Log Gaussian, up to a common additive constant, for all stars in each model.
    return -.5*np.concatenate([d/det,a/det,-2*c/det],axis=1),-.5*np.log(det).sum(axis=1)

def score(mock, predictors):
    """Input contains anonymous catalog measurements only."""
    x,y=mock.transpose(1,0,2)
    stats=np.concatenate([x*x,y*y,x*y],axis=1)
    likelihood=[logsumexp(stats @ coeff.T + const,axis=1)-np.log(len(const))
                for coeff,const in predictors]
    return likelihood[1]-likelihood[0]

def relative_mock(intrinsic, noise, neighbors):
    if neighbors is None:
        return intrinsic+noise
    # Follow the paper's mock order. Actual upstream reference stars are unpublished.
    return intrinsic-np.median(intrinsic[:,:,neighbors],axis=3)+noise

def experiment(families, error, positions, correction, count, rng, predictors):
    neighbors=None
    if correction:
        neighbors=cKDTree(positions.T).query(positions.T,k=correction+1)[1][:,1:]
    truth=np.repeat([0,1],count)
    rng.shuffle(truth)
    scores=[]
    for start in range(0,len(truth),100):
        labels=truth[start:start+100]
        catalog=np.empty((len(labels),2,len(positions.T)))
        for g,f in enumerate(families):
            ids=np.flatnonzero(labels==g)
            cov,_=f.sample(rng.random(len(ids)))
            a,d,c=cov.transpose(1,0,2)
            z0,z1=rng.normal(size=(2,len(ids),a.shape[1]))
            assert np.all(a>0) and np.all(d-c*c/a>0)
            v=np.stack([np.sqrt(a)*z0,c/np.sqrt(a)*z0+np.sqrt(d-c*c/a)*z1],axis=1)
            noise=rng.normal(size=v.shape)*error
            catalog[ids]=relative_mock(v,noise,neighbors)
        scores.extend(score(catalog,predictors))
    return truth,np.array(scores)

def metrics(cal, test):
    gl,sl=cal
    g,s=test
    lo=min(0.,np.quantile(sl[gl==1],.05))
    hi=max(0.,np.quantile(sl[gl==0],.95))
    out={'threshold_core':lo,'threshold_cusp':hi}
    for v,name in [(0,'core'),(1,'cusp')]:
        ss=s[g==v]
        out[name]={'power':np.mean(ss<lo if v==0 else ss>hi),
                   'false_call':np.mean(ss>hi if v==0 else ss<lo),
                   'forced_correct':np.mean(ss<0 if v==0 else ss>0)}
    return out

def run(file, correction, resolved, ntrain, ncal, ntest, seed, output, error_scale=1.):
    fit=np.load(file)
    p,t=fit['params'],fit['templates']
    lo,h=inputs(False)
    error=h[2:4]*4.74047*85.8*error_scale
    pos=sky(*h[:2])
    families=[Family(p[(p[:,0]==g)&((g==1)|(p[:,2]>=7*175)| (not resolved))],t) for g in (0,1)]
    predictors=[]
    summary={}
    for f,name in zip(families,['core','cusp']):
        cov,r=f.sample((np.arange(ntrain)+.5)/ntrain)
        predictors.append(coefficients(cov,error))
        ranges={}
        for j,key in [(2,'scale_pc'),(3,'b'),(4,'mass_300_1e7'),(5,'cosi')]:
            ranges[key]=np.quantile(r[:,j],[.1,.5,.9]).tolist()
        summary[name]={'posterior_10_50_90':ranges,
                       'average_sigma_RA_DE_kms':np.sqrt(np.mean(cov[:,:2,:],axis=(0,2))).tolist(),
                       'max_marginal_logL':f.rows[:,-2].max()}
    cal_rng,test_rng=[np.random.default_rng(a) for a in np.random.SeedSequence(seed).spawn(2)]
    cal=experiment(families,error,pos,correction,ncal,cal_rng,predictors)
    test=experiment(families,error,pos,correction,ntest,test_rng,predictors)
    result={'local_neighbors':correction,'resolved_core':resolved,'seed':seed,'ncal_per_family':ncal,
            'ntest_per_family':ntest,'predictive_templates':ntrain,'fits':summary,**metrics(cal,test)}
    if error_scale!=1.: result['error_scale']=error_scale
    Path(output).write_text(json.dumps(result,indent=2)+'\n')
    print(output, result['core'],result['cusp'],flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('fit')
    p.add_argument('output')
    p.add_argument('--neighbors',type=int,default=0)
    p.add_argument('--resolved',action='store_true')
    p.add_argument('--ntrain',type=int,default=512)
    p.add_argument('--ncal',type=int,default=3000)
    p.add_argument('--ntest',type=int,default=4000)
    p.add_argument('--seed',type=int,default=519842)
    p.add_argument('--error-scale',type=float,default=1.)
    a=p.parse_args()
    run(a.fit,a.neighbors,a.resolved,a.ntrain,a.ncal,a.ntest,a.seed,a.output,a.error_scale)
