"""Fixed encounter templates, clean-sample power and contaminant-aware empirical score."""
from pathlib import Path
import json,sys,zipfile
import numpy as np
import pandas as pd
from scipy.special import logsumexp, ndtr
from scipy.stats import norm
from astropy import coordinates as co, units as u
from footprint import sphere, read
ROOT=Path(__file__).resolve().parent
R=np.array([[-.4776303088,-.1738432154,.8611897727],[.510844589,-.8524449229,.111245042],
            [.7147776536,.4930681392,.4959603976]])

def sample(w=.35,fresh=False):
    d=pd.read_csv(ROOT/'design.csv',float_precision='round_trip')
    spur=np.abs(d.d_spur)<=w
    main=np.abs(d.d_main)<=w
    d=d[d.x.between(-35.5,-31)&(spur^main)&(~d.earlier_hecto if fresh else True)].copy()
    d['spur']=spur.loc[d.index]
    p=pd.read_csv(ROOT/'particles.csv')
    for model in 'AB':
        z=p[p.model==model]
        pred=np.zeros(len(d))
        for side,cut in [(True,z.phi2>.65),(False,z.phi2<.55)]:
            v=z[cut].sort_values('phi1')
            xx=d.x[d.spur==side]
            assert np.all((xx>=v.phi1.min())&(xx<=v.phi1.max()))
            # Kernel median describes the central published branch even where the loop folds.
            def smooth(x):
                near=v.iloc[np.argsort(np.abs(v.phi1-x))[:3]]
                return np.median(near.delta_v)
            pred[d.spur==side]=[smooth(x) for x in xx]
        d[model]=pred
    d['zero']=0.
    return d

def power(d,sigma):
    X=np.column_stack([np.ones(len(d)),d.x+33])
    out={}
    for a,b in [('A','zero'),('B','zero'),('A','B')]:
        diff=(d[a]-d[b]).values
        rr=diff-X@np.linalg.lstsq(X,diff,rcond=None)[0]
        sn=np.linalg.norm(rr)/sigma
        out[a+'_'+b]=float(ndtr(sn-norm.ppf(.95)))
    return out

def solar_projection(x,y):
    conf=co.galactocentric_frame_defaults.get_from_registry('v4.0')['parameters']
    rest=co.Galactocentric(x=0*u.kpc,y=0*u.kpc,z=0*u.kpc,v_x=0*u.km/u.s,
               v_y=0*u.km/u.s,v_z=0*u.km/u.s,**conf).transform_to(co.ICRS())
    return (sphere(x,y)@R)@rest.velocity.d_xyz.to_value(u.km/u.s)

def observe(d,path):
    with zipfile.ZipFile(path) as z:
        parent=read(z,'Figure4_vgsr_top_stars')
        cat=read(z,'Table7')
    # Validate on sky positions far from the test region.
    off=(cat['phi1']< -40)|(cat['phi1']> -25)
    err=np.max(abs(cat['VGSR'][off]+solar_projection(cat['phi1'][off],cat['phi2'][off])-cat['V_LOS'][off]))
    assert err<.001,err
    lon=np.array(parent['phi1'])
    ix=np.array([np.argmin(abs(lon-x)) for x in d.x])
    assert np.max(abs(lon[ix]-d.x))<1e-11 and len(np.unique(ix))==len(ix)
    return np.asarray(parent['vgsr'][ix])+solar_projection(d.x,d.y),float(err)

def infer(d,obs,sig=4,fg=.2,interval=False):
    intercept=np.arange(-250,101,.5)
    slope=np.arange(-20,10.1,.25)
    mu=intercept[:,None,None]+slope[None,:,None]*(d.x.to_numpy()+33)
    bg=fg*norm.pdf(obs,scale=120.)
    def terms(offset):
        return np.log((1-fg)*np.exp(-.5*((obs-mu-offset)/sig)**2)/(np.sqrt(2*np.pi)*sig)+bg)
    scores=np.array([logsumexp(terms(d[k].to_numpy()).sum(axis=-1)) for k in ['zero','A','B']])
    result={'n_spur':int(d.spur.sum()),'n_main':int((~d.spur).sum()),'logL_A_zero':float(scores[1]-scores[0]),
            'logL_B_zero':float(scores[2]-scores[0])}
    if interval:
        shift=np.arange(-30,30.01,.2)
        resolved=d.spur.to_numpy()
        main=terms(np.zeros(len(d)))[:,:,~resolved].sum(axis=-1)
        m=mu[:,:,resolved];y=obs[resolved]
        logp=[]
        for x in shift:
            gg=(1-fg)*np.exp(-.5*((y-m-x)/sig)**2)/(np.sqrt(2*np.pi)*sig)+bg[resolved]
            logp.append(logsumexp(main+np.log(gg).sum(axis=-1)))
        pp=np.exp(logp-logsumexp(logp))
        result['shift_2p5_50_97p5']=np.interp([.025,.5,.975],np.cumsum(pp)-pp/2,shift).tolist()
    return result
if __name__=='__main__':
    d=sample()
    out={'mean_spur_prediction':{k:float(d.loc[d.spur,k].mean()-d.loc[~d.spur,k].mean()) for k in ['A','B']},
         'clean_power':{s:power(d,s) for s in [2.5,4,6]},'fresh_clean_power':power(sample(fresh=True),4)}
    (ROOT/'power.json').write_text(json.dumps(out,indent=2)+'\n')
    if len(sys.argv)>1:
        scores={}
        for name,w,sg,fg,fresh in [('primary',.35,4,.2,False),('narrow',.25,4,.2,False),('wide',.5,4,.2,False),
                  ('cold',.35,2.5,.2,False),('hot',.35,6,.2,False),('low_foreground',.35,4,.1,False),
                  ('high_foreground',.35,4,.4,False),('fresh',.35,4,.2,True)]:
            dd=sample(w,fresh)
            obs,err=observe(dd,sys.argv[1])
            scores[name]=infer(dd,obs,sg,fg,interval=name in ['primary','cold','hot'])
        scores['frame_check_max_kms']=err
        (ROOT/'scores.json').write_text(json.dumps(scores,indent=2)+'\n')
