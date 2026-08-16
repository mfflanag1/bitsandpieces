"""EXTEND direction: take the N=20 degree-SAT model, check against FULL tau=3.
Enumerate every interior down-set X (no arc enters) with |delta^+(X)| < 3, and
classify whether each is profile-defined (an H-cut).  Confirms: not repairable,
because our theorem forces min-dicut <= 1 for ALL C-bar-7 profile DAGs."""
from verifier import Digraph, sources, dicut_arcs, min_dicut

ARCS=[(0,1),(0,2),(0,3),(1,14),(2,8),(3,7),(3,16),(4,5),(4,6),(4,7),(5,6),(5,7),
      (6,7),(8,9),(8,10),(8,11),(9,10),(9,11),(10,11),(12,13),(12,14),(12,15),
      (13,14),(13,15),(14,15),(16,17),(16,18),(16,19),(17,19),(18,19)]
# profiles from the SAT model (scratch_repro.py output)
PROF={0:{0,1,2,3,4,5,6},1:{0,1,2,3},2:{0,1,2,6},3:{1,2,3,4},
      4:{1},5:{1},6:{1},7:{1},8:{2},9:{2},10:{2},11:{2},
      12:{3},13:{3},14:{3},15:{3},16:{4},17:{4},18:{4},19:{4}}
D=Digraph(20,ARCS)
tau,wit=min_dicut(D)
print("N=20 model: true min-dicut =",tau,"witness X=",sorted(wit),"|X|=",len(wit))

# full dicut profile + all violating interior down-sets
from collections import Counter
prof=Counter(); small=[]
for S in sources(D):
    cut=len(dicut_arcs(D,S))
    prof[cut]+=1
    if cut<3 and 0<len(S)<20:
        small.append((cut,frozenset(S)))
print("dicut-size distribution over all nontrivial down-sets:",dict(sorted(prof.items())))
print("number of interior down-sets with cut<3:",len(small))

def is_profile_defined(X):
    # X profile-defined iff membership depends only on profile AND up-closed in profiles:
    # for all u,v with same profile, both in or both out; and closed under >= profile.
    prof_in={}
    for v in X: prof_in.setdefault(frozenset(PROF[v]),set()).add(v)
    # every vertex with a profile present in X must be fully in X (else splits a class)
    for v in range(20):
        pf=frozenset(PROF[v])
        if pf in prof_in and v not in X: return "splits-class"
    # up-closed: if profile P in X-profiles and P' superset realized, P' in X
    Xprofs=set(frozenset(PROF[v]) for v in X)
    allprofs=set(frozenset(PROF[v]) for v in range(20))
    for P in Xprofs:
        for Q in allprofs:
            if P<=Q and Q not in Xprofs: return "not-up-closed"
    return "profile-defined(H-cut)"

kinds=Counter()
mincut_examples={}
for cut,S in small:
    k=is_profile_defined(S)
    kinds[(cut,k)]+=1
    if cut not in mincut_examples:
        mincut_examples[cut]=(sorted(S),k)
print("interior violators by (cut, kind):",dict(kinds))
print("smallest-cut examples:")
for cut in sorted(mincut_examples):
    S,k=mincut_examples[cut]
    print(f"   cut={cut}: {k}: X={S}")
