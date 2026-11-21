"""Reconstruct DESI pre-RV sample sky positions without reading individual velocities."""
import io
from pathlib import Path
import sys
import zipfile
import numpy as np
import pandas as pd
from astropy.table import Table
from scipy.spatial import cKDTree
ROOT=Path(__file__).resolve().parent

def read(z,name):
    return Table.read(io.BytesIO(z.read('Jarvis_GD1_DESI_DR2_Zenodo/'+name+'.fits')))

def sphere(x,y):
    l,b=np.deg2rad([x,y])
    return np.column_stack([np.cos(l)*np.cos(b),np.sin(l)*np.cos(b),np.sin(b)])

def near(x,y,refx,refy):
    return cKDTree(sphere(refx,refy)).query(sphere(x,y))[0]*206265<1

def enroll(zipname,hecto,wide,tight,dr1,spfile,mainfile):
    with zipfile.ZipFile(zipname) as z:
        pos=read(z,'Figure1_dr2')
        parent=np.asarray(read(z,'Figure4_vgsr_top_stars')['phi1'])
        candidates=read(z,'Table7')
    assert len(np.unique(parent))==len(parent)==1314
    geo=pd.DataFrame({'x':np.asarray(pos['phi1_dr2'],float),'y':np.asarray(pos['phi2_edr'],float)})
    sel=geo[geo.x.isin(parent)].drop_duplicates()
    assert len(sel)==len(parent) and sel.x.is_unique
    audited=sel.merge(pd.DataFrame({'x':np.asarray(candidates['phi1'],float),'y2':np.asarray(candidates['phi2'],float)}), on='x')
    assert len(audited)>400 and np.max(np.abs(audited.y-audited.y2))<1.e-8
    h=Table.read(hecto)
    # Check Hectochelle coords and de Boer sample directly in GD-1 angular coordinates.
    df=sel[sel.x.between(-38.,-29.91)].copy()
    df['earlier_hecto']=near(df.x,df.y,h['phi1'],h['phi2'])
    for label,file in [('phot_wide',wide),('phot_tight',tight)]:
        q=np.loadtxt(file,usecols=(16,17))
        df[label]=near(df.x,df.y,*q.T)
    # Rotate the public DR1 coordinates with the Koposov (2010) GD-1 rotation.
    rot=np.array([[-.4776303088,-.1738432154,.8611897727],[.510844589,-.8524449229,.111245042],
                  [.7147776536,.4930681392,.4959603976]])
    other=pd.read_csv(dr1)
    a,b,c=(sphere(other.target_ra,other.target_dec)@rot.T).T
    df['public_dr1']=near(df.x,df.y,np.rad2deg(np.arctan2(b,a)),np.rad2deg(np.arcsin(c)))
    sp=np.load(spfile)
    df['d_spur']=df.y-np.interp(df.x,sp['x'],sp['y'])
    df['d_main']=df.y-np.polyval(np.load(mainfile),df.x)
    df['table7']=df.x.isin(np.asarray(candidates['phi1'],float))
    df.sort_values('x').to_csv(ROOT/'design.csv',index=False,float_format='%.16g')
    return len(audited)
if __name__=='__main__':print('Verified coordinates',enroll(*sys.argv[1:]))
