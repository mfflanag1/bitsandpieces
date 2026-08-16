# Clarify the residual. Goal is chi<=3, NOT perfection. Census over all n<=7 tau=3:
#  - do harmless odd holes C5 (chi=3) actually occur in conflict graphs?
#  - any odd ANTIhole (smallest C7-bar, needs >=7 verts)?  [perfection completeness]
#  - reconfirm max chi and max omega.
import itertools
from verifier import Digraph, min_dicut, all_dicuts
from tau3_theory import cut_size_profile, conflict_graph_size3, chromatic_le_3

def is_induced_cycle(S, adj):
    S=set(S)
    if any(sum(1 for u in adj.get(v,()) if u in S)!=2 for v in S): return False
    start=next(iter(S)); prev=None; cur=start; seen=0
    while True:
        nxt=[u for u in adj[cur] if u in S and u!=prev]
        if not nxt: return False
        cur,prev=nxt[0],cur; seen+=1
        if cur==start: break
        if seen>len(S): return False
    return seen==len(S)

def has_odd_hole(V,adj):
    V=list(V)
    for k in (5,7):
        if k>len(V): break
        for Ssub in itertools.combinations(V,k):
            if is_induced_cycle(Ssub,adj): return k
    return 0

def comp_adj(V,adj):
    V=set(V); ca={v:(V-{v}-adj.get(v,set())) for v in V}
    return ca

def has_odd_antihole(V,adj):
    ca=comp_adj(V,adj)  # antihole = hole in complement
    return has_odd_hole(V,ca)

oddhole=antihole=0; maxchi_ge4=0; withhub=0; checked=0
for n in range(4,8):
    slots=[(i,j) for i in range(n) for j in range(i+1,n)]
    for mask in range(1<<len(slots)):
        arcs=[slots[k] for k in range(len(slots)) if (mask>>k)&1]
        if len(arcs)<3: continue
        D=Digraph(n,arcs)
        tau,_=min_dicut(D)
        if tau==float('inf') or tau!=3: continue
        dc=all_dicuts(D); prof,mins=cut_size_profile(D,dc)
        V,adj,tri=conflict_graph_size3(mins)
        if len(V)<5: continue
        checked+=1
        h=has_odd_hole(V,adj)
        if h: oddhole+=1
        a=has_odd_antihole(V,adj)
        if a: antihole+=1
        if not chromatic_le_3(V,adj): maxchi_ge4+=1
print(f"n<=7 tau=3 conflict graphs (>=5 verts): {checked}")
print(f"  with an induced ODD HOLE (harmless, chi=3): {oddhole}")
print(f"  with an induced ODD ANTIHOLE: {antihole}")
print(f"  with chi>=4 (would break packing): {maxchi_ge4}")
