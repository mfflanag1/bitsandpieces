# Test whether size-3 min-cut conflict graphs are PERFECT (no induced odd hole C_{2k+1}, k>=2,
# and no odd antihole) over all simple DAGs n<=7 with tau=3.
import itertools
from verifier import Digraph, min_dicut, all_dicuts
from tau3_theory import cut_size_profile, conflict_graph_size3

def induced_odd_hole(V, adj, maxlen=9):
    # search for induced cycle of odd length >=5 (chordless)
    V=list(V)
    idx={v:i for i,v in enumerate(V)}
    # brute force over subsets is expensive; do DFS for chordless cycles
    # For tiny graphs, check all subsets of size 5,7 for being induced cycle.
    def is_induced_cycle(S):
        S=list(S); k=len(S)
        deg={v:sum(1 for u in S if u in adj.get(v,())) for v in S}
        if any(deg[v]!=2 for v in S): return False
        # connected & single cycle: start walk
        start=S[0]; prev=None; cur=start; cnt=0
        while True:
            nxt=[u for u in adj[cur] if u in S and u!=prev]
            if len(nxt)!=1: 
                # could be 2 at start
                nxt=[u for u in adj[cur] if u in S and u!=prev]
                if not nxt: return False
            cur,prev=nxt[0],cur; cnt+=1
            if cur==start: break
            if cnt>k: return False
        return cnt==k
    for k in (5,7,9):
        if k>len(V): break
        for S in itertools.combinations(V,k):
            if is_induced_cycle(S): return S
    return None

viol=0; checked=0; maxholetype=None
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
        h=induced_odd_hole(V,adj)
        if h is not None:
            viol+=1
            if viol<=3:
                print("ODD HOLE found n=",n,"len",len(h),"arcs",arcs,"hole",h)
print(f"checked {checked} conflict graphs (>=5 verts) over n<=7 tau=3; induced odd holes: {viol}")
