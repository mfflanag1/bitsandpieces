"""LOS adequacy, rescaling and HST local-reference sensitivity."""
import sys
import json
from pathlib import Path
import numpy as np
from scipy.spatial import cKDTree
from run import data, Family, B, M, Geometry, A, PA, D, STARS, REFERENCE_MASS, REFERENCE_LENGTH, moments
from jeans import G
from simulate import coefficients, experiment, metrics

def run(file):
    xy,tr,pm,hst,noise,hnoise,design=data()
    with np.load(file) as archive:
        fit={k:archive[k] for k in archive.files}
    use=tr['measured']
    radius=np.linalg.norm(xy,axis=0)
    ix=np.flatnonzero(use)
    bins=np.array_split(ix[np.argsort(radius[ix])],6)
    results={}
    for g in (0,1):
        like=fit['like0'].copy()
        like[fit['params'][:,0]!=g]=-np.inf
        j,m,b=np.unravel_index(np.argmax(like),like.shape)
        basis=fit['tensor0'][j]
        var=(basis[0]+B[b]*basis[1]+M[m]*(basis[2]+B[b]*basis[3]))[0]+tr['err']**2
        results[str(g)]={'scale_pc':fit['params'][j,2],'b':B[b],'mass_300':1e7*M[m],
            'radial_bin_observed_model_LOS_rms':[np.sqrt(np.mean(tr['vel'][i]**2)/np.mean(var[i])) for i in bins]}
    k=REFERENCE_LENGTH/A
    gx=Geometry(xy[:,hst]*k,.3,qobs=1.)
    v,_=gx.project(tuple(f*k*STARS/REFERENCE_MASS for f in gx.star_force()))
    target=3*np.pi*G*STARS/(64*A)/np.sqrt(1+(radius[hst]/A)**2)
    maxerr=np.max(abs((v[0]+v[1])[:3]/target-1))
    assert maxerr<.001
    c=.37
    s=np.sqrt(1-c*c)
    orient=np.array([[1,0,0],[0,c,-s],[0,s,c]])
    onsky=np.array([[np.sin(PA),-np.cos(PA),0],[np.cos(PA),np.sin(PA),0],[0,0,1]])
    intrinsic=np.array([[100,8,0],[8,92,0],[0,0,71]])
    J=orient@intrinsic@orient.T
    T=onsky@J@onsky.T
    delta=np.max(abs(moments([J[2,2],J[0,0],J[1,1],J[0,1]],c)-T[[2,0,1,0,0,1],[2,0,1,1,2,2]]))
    assert delta<1e-10
    fit['tensor0']=fit['tensor0'][:,:,:,hst]
    t={key:value[hst] for key,value in tr.items()}
    assert not np.any(t['measured'])
    t['noise']=hnoise[hst].transpose(1,2,0)
    errors=np.sqrt(hnoise[hst][:,[0,1],[0,1]].T)
    class HST:
        def __init__(self,g):
            self.family=Family(fit,[t],g,0)
            self.rng=None
        def sample(self,u):
            return self.family.draw(len(u),self.rng)[:,2:],None
    families=[HST(g) for g in (0,1)]
    streams=[np.random.default_rng(seed) for seed in np.random.SeedSequence(8861).spawn(6)]
    predictors=[]
    for g,f in enumerate(families):
        f.rng=streams[g]
        cov=np.concatenate([f.sample(np.zeros(32))[0] for _ in range(16)])
        predictors.append(coefficients(cov,errors))
    for g,f in enumerate(families):f.rng=streams[2+g]
    cal=experiment(families,errors,xy[:,hst],10,3000,streams[4],predictors)
    test=experiment(families,errors,xy[:,hst],10,4000,streams[5],predictors)
    return dict(LOS=results,rotation_max_err=delta,analytic_spherical_variance_max_fractional_err=maxerr,
                HST_ten_neighbor_approximation=metrics(cal,test))

if __name__=='__main__':
    Path(sys.argv[2]).write_text(json.dumps(run(sys.argv[1]),indent=2)+'\n')
