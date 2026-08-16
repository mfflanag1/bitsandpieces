# For two size-3 dicuts A,B sharing EXACTLY 1 arc h, at tau=3 with nontrivial meet&join:
# modularity => cut(meet),cut(join) are BOTH size 3, BOTH contain h, and together they
# partition the 4 non-shared arcs into two pairs. Verify on tau=3 DAGs.
import random
from collections import Counter
from verifier import Digraph, sources, dicut_arcs, min_dicut
rng=random.Random(3)
tested=0; ok=0; bad=0
for _ in range(20000):
    n=rng.randint(5,9); arcs=[]
    for i in range(n):
        for j in range(i+1,n):
            if rng.random()<0.55:
                for _ in range(rng.randint(1,2)): arcs.append((i,j))
    if len(arcs)<3: continue
    D=Digraph(n,arcs)
    tau,_=min_dicut(D)
    if tau!=3: continue
    tested+=1
    S3=[(frozenset(s),frozenset(dicut_arcs(D,s))) for s in sources(D) if len(dicut_arcs(D,s))==3]
    for i in range(len(S3)):
        for j in range(i+1,len(S3)):
            (A,cA),(B,cB)=S3[i],S3[j]
            if len(cA&cB)!=1: continue
            inter=A&B; uni=A|B
            if not inter or inter==frozenset(range(n)): continue
            if not uni or uni==frozenset(range(n)): continue
            cI=frozenset(dicut_arcs(D,inter)); cU=frozenset(dicut_arcs(D,uni))
            h=next(iter(cA&cB))
            # claim: |cI|==|cU|==3, h in both, cI cup cU == cA cup cB (as sets over 5 arcs w/ h twice)
            claim = (len(cI)==3 and len(cU)==3 and h in cI and h in cU and (cI|cU)==(cA|cB))
            if claim: ok+=1
            else: bad+=1
    if tested>=500: break
print(f"tau=3 DAGs tested {tested}; share-exactly-1 pairs: ok {ok}, violations {bad}")
