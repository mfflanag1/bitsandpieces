"""Dump concrete 'hard' triangles (pairwise cuts all have distinct thirds) with
full geometry: the three down-sets A,B,K, their meets/joins, and the {a,b,c}
down-set, to reveal the H1 construction."""
import itertools
from verifier import Digraph, min_dicut, all_dicuts, sources
from tau3_theory import cut_size_profile, conflict_graph_size3

def cutset(D,S):
    return frozenset(i for i,(u,v) in enumerate(D.arcs) if u in S and v not in S)

def dump(nmax=6, limit=4):
    shown=0
    for n in range(4,nmax+1):
        slots=[(i,j) for i in range(n) for j in range(i+1,n)]
        for mask in range(1<<len(slots)):
            arcs=[slots[k] for k in range(len(slots)) if (mask>>k)&1]
            if len(arcs)<3: continue
            D=Digraph(n,arcs)
            tau,_=min_dicut(D)
            if tau==float('inf') or tau!=3: continue
            dc=all_dicuts(D); prof,mins=cut_size_profile(D,dc)
            V,adj,tri=conflict_graph_size3(mins)
            if len(V)<3: continue
            tights=[(cutset(D,set(S)),set(S)) for S in sources(D) if len(cutset(D,set(S)))==3]
            for a,b,c in itertools.combinations(list(V),3):
                if not (b in adj[a] and c in adj[a] and c in adj[b]): continue
                SAs=[S for (C,S) in tights if a in C and b in C and c not in C]
                SBs=[S for (C,S) in tights if a in C and c in C and b not in C]
                SKs=[S for (C,S) in tights if b in C and c in C and a not in C]
                if not (SAs and SBs and SKs): continue
                ST=[S for (C,S) in tights if C==frozenset((a,b,c))]
                A=SAs[0]; B=SBs[0]; K=SKs[0]
                print(f"\n=== hard triangle n={n} arcs={arcs}")
                print(f"  a={a}{D.arcs[a]} b={b}{D.arcs[b]} c={c}{D.arcs[c]}")
                print(f"  A(a,b) src={sorted(A)} cut={sorted(cutset(D,A))}")
                print(f"  B(a,c) src={sorted(B)} cut={sorted(cutset(D,B))}")
                print(f"  K(b,c) src={sorted(K)} cut={sorted(cutset(D,K))}")
                print(f"  {{a,b,c}} down-sets: {[sorted(S) for S in ST]}")
                for nm,T in [('A&B',A&B),('A|B',A|B),('A&K',A&K),('B&K',B&K),
                             ('A&B&K',A&B&K),('A|B|K',A|B|K),('(A|B)&K',(A|B)&K),
                             ('(A&B)|K',(A&B)|K),('(A&K)|(B&K)',(A&K)|(B&K)),
                             ('(A|K)&(B|K)',(A|K)&(B|K))]:
                    tag='' if not(0<len(T)<n) else f"cut={sorted(cutset(D,T))}"
                    star=' <== {a,b,c}!' if (0<len(T)<n and cutset(D,T)==frozenset((a,b,c))) else ''
                    print(f"    {nm:14} src={sorted(T)} {tag}{star}")
                shown+=1
                if shown>=limit: return
if __name__=='__main__':
    dump()
