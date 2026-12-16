import json
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
n=8; full=(1<<n)-1
edges=[(0,4),(0,5),(0,6),(0,7),(1,3),(1,5),(1,6),(1,7),(2,3),(2,4),(2,6),(2,7),(3,6),(3,7),(4,5),(4,7),(5,7),(6,7)]
adj=[0]*n
for a,b in edges: adj[a]|=1<<b; adj[b]|=1<<a
def connected(m):
 if not m:return False
 reach=m&-m
 while True:
  g=reach
  for i in range(n):
   if reach>>i&1:g|=adj[i]&m
  if g==reach:return g==m
  reach=g
cuts=[m for m in range(1,full) if m&1 and connected(m) and connected(full^m)]
row={m:[m>>i&1 for i in range(n)]+[1] for m in range(1,full)}
cnt=0
def solve(a,eq,signs,uncut):
 global cnt
 cnt+=1
 res=linprog([0]*n+[-1],A_ub=[row[x] for x in signs] or None,b_ub=[15]*len(signs) or None,A_eq=eq,b_eq=[15,15],bounds=[(0,None)]*n+[(None,15)],method='highs')
 assert res.success,res
 val=res.x[-1]
 if val<2+1e-7 and signs:
  z=[Fraction(float(-f)).limit_denominator(100000) for f in res.ineqlin.marginals]
  total=sum(z)
  if total==1 and min(z)>=0:
   wm=[sum(zz for mask,zz in zip(signs,z) if mask>>i&1) for i in range(n)]
   rhs=min(wm[i] for i in range(n) if a>>i&1)+min(wm[i] for i in range(n) if not a>>i&1)
   if rhs>=Fraction(13,15):
    return {'dual':[[m,w.numerator,w.denominator] for m,w in zip(signs,z) if w]}
 if not uncut:
  print('possible improvement',a,[str(Fraction(float(x)).limit_denominator(1000000)) for x in res.x],flush=True)
  raise ValueError
 b=min(uncut,key=lambda m:abs(15-sum(res.x[i] for i in range(n) if m>>i&1)))
 tail=[m for m in uncut if m!=b]
 return {'branch':b,'children':[solve(a,eq,signs+[j],tail) for j in [b,full^b]]}
ans={}
for a in range(1,full):
 if a&1 and a not in cuts:
  eq=[row[a][:-1]+[0],row[full^a][:-1]+[0]]
  ans[a]=solve(a,eq,[],cuts)
  print(a,cnt,flush=True)
with open('certificate.json','w') as f:json.dump(ans,f,separators=(',',':'))
print('cuts',len(cuts),'roots',len(ans),'nodes',cnt)
