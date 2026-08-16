# Heavy targeted search for induced odd wheel (chi>=4, omega<=3) at n=8..13,
# dense generation with an explicit hub arc + auxiliary arcs. Any chi>=4 confirmed by ILP.
import random
from itertools import combinations
from verifier import Digraph, min_dicut, all_dicuts, pack_exists, pack_exists_ilp
from tau3_theory import cut_size_profile, conflict_graph_size3, chromatic_le_3
from tau3_wheel import clique_number, arc_cutdeg

def gen(n, rng):
    arcs=[(0,n-1)]  # hub s->t
    s,t=0,n-1
    mids=list(range(1,n-1))
    # random dense forward structure with fan in/out to s,t to build many size-3 cuts
    for m in mids:
        if rng.random()<0.6: arcs.append((s,m))
        if rng.random()<0.6: arcs.append((m,t))
    for a,b in combinations(mids,2):
        if rng.random()<rng.uniform(0.25,0.7): arcs.append((a,b))
    # a few parallels to shift cut sizes toward 3
    for _ in range(rng.randint(0,2)):
        if arcs: arcs.append(rng.choice(arcs))
    return Digraph(n,arcs)

rng=random.Random(99)
tested=0; hits=0; maxcd=0
for it in range(120000):
    n=rng.randint(8,13)
    D=gen(n,rng)
    if D.m<3: continue
    tau,_=min_dicut(D)
    if tau==float('inf') or tau!=3: continue
    dc=all_dicuts(D)
    prof,mins=cut_size_profile(D,dc)
    V,adj,tri=conflict_graph_size3(mins)
    if len(V)<5: continue
    tested+=1
    maxcd=max(maxcd,arc_cutdeg(mins))
    if not chromatic_le_3(V,adj):
        w=clique_number(V,adj)
        pack3=pack_exists(D,3,dc)
        conf=(not pack3) and (not pack_exists_ilp(D,3,dc))
        print(f"*** CHI>=4 n={n} tau=3 omega={w} pack3={pack3} confirmed={conf} arcs={list(D.arcs)}")
        hits+=1
    if it and it%40000==0: print(f"  ...{it} its, tested {tested}, hits {hits}, maxcutdeg {maxcd}")
print(f"FINAL: tested {tested} tau=3 size-3-cut instances n=8..13; chi>=4 hits {hits}; max arc cut-degree {maxcd}")
