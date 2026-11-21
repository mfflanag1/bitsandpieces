"""Extract design columns only, and join the released member IDs to epoch-averaged LOS."""
from pathlib import Path
import csv
import sys
import numpy as np
out=Path(__file__).resolve().parent
stars, memberlist, walkercat, gaiacat=map(Path,sys.argv[1:])
pm=np.loadtxt(stars,usecols=(0,1,3,5,8))
assert np.all(pm[:,2:4]>0) and len(set(pm[:,-1]))==len(pm)
np.savetxt(out/'hst.csv',pm,delimiter=',',header='ra,dec,e_ra,e_dec,id',comments='',fmt=['%.8f','%.8f','%.8f','%.8f','%d'])
ids=set(np.loadtxt(memberlist,dtype=str,ndmin=1))
with gaiacat.open() as f: gaia={r['source_id']:r for r in csv.DictReader(f)}
seen=set()
with walkercat.open() as f,(out/'los.csv').open('w') as dest:
    rows=csv.DictReader((s for s in f if s.strip() and not s.startswith('#')),delimiter='\t')
    w=csv.writer(dest)
    w.writerow(['id','ra','dec','v','err','gid','e_ra','e_dec','rho'])
    for r in rows:
        sid=r['ObjID'].strip()
        if sid not in ids:continue
        assert sid not in seen and int(r['Goodobs'])==1
        seen.add(sid)
        gid=r['Gaia'].strip()
        g=gaia.get(gid,{})
        w.writerow([sid,*[r[k].strip() for k in ['RAJ2000','DEJ2000','VlosAvg','e_VlosAvg']],gid,
                    *[g.get(k,'nan') for k in ['pmra_error','pmdec_error','pmra_pmdec_corr']]])
assert seen==ids,(len(seen),len(ids),list(ids-seen)[:2])
print('HST, spectra',len(pm),len(ids))
