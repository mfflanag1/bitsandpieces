"""Extract original A/B model particle positions and velocities from vector markers."""
from collections import defaultdict
from pathlib import Path
import sys
import numpy as np
from pypdf import PdfReader
from scipy.spatial import cKDTree
def markers(file):
    pts=defaultdict(list)
    state=(0.,0.,None)
    stack=[]
    for args,op in PdfReader(file).pages[0].get_contents().operations:
        if op==b'q':stack.append(state)
        elif op==b'Q':state=stack.pop()
        elif op==b're':state=(state[0],state[1],np.array(args,float))
        elif op==b'cm':
            a,b,c,d,x,y=map(float,args)
            state=(state[0]+x,state[1]+y,state[2])
        elif op==b'Do' and str(args[0]).startswith('/M') and state[2] is not None:
            x,y,rect=state
            pts[str(args[0])].append([(x-rect[0])/rect[2]*30-55,(y-rect[1])/rect[3]*8-4,y])
    return {k:np.array(v) for k,v in pts.items()}
def extract(shape,vel,out):
    morph,rv=markers(shape),markers(vel)
    rows=[]
    for name,m,v in [('A','/M3','/M0'),('B','/M6','/M2')]:
        h=morph[m]
        spec=rv[v]
        dist,ix=cKDTree(h[:,:1]).query(spec[:,:1])
        x=spec[:,0]
        use=(x>=-39)&(x<=-29)&(dist<.00002)
        assert np.all(dist[(x>=-39)&(x<=-29)]<.00002)
        for lon,lat,yp in zip(x[use],h[ix[use],1],spec[use,2]):
            rows.append([name,lon,lat,(yp-434.055747)*2.5/(472.30866-434.055747)])
    np.savetxt(out,rows,delimiter=',',fmt='%s',header='model,phi1,phi2,delta_v',comments='')
if __name__=='__main__':extract(*sys.argv[1:])
