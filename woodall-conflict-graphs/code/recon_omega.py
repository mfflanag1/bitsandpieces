"""
Reconnaissance for the omega<=3 lemma.

Over all tau=3 DAGs n<=NMAX, examine conflict-graph triangles and cliques:
  (H1) Is every triangle {a,b,c} realized as a SINGLE tight cut delta+(T)={a,b,c}?
       If yes, a K4 subgraph would make all four of its triangles tight cuts =
       the K4-pattern, ruled out in TAU3_REPORT section 3  ==> omega<=3.
  Also: max clique size; for triangles NOT a single tight cut, dump the 3 cuts.
  Also: largest set of pairwise-conflicting arcs and the cut structure.
"""
import sys, itertools
from collections import Counter
from verifier import Digraph, min_dicut, all_dicuts
from tau3_theory import cut_size_profile, conflict_graph_size3

def run(nmax):
    tri_total=0; tri_single=0; tri_multi=0
    multi_examples=[]
    maxclique=0
    checked=0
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
            checked+=1
            tights=set(frozenset(C) for C in mins if len(C)==3)
            # all triangles in conflict graph
            Vl=list(V)
            for a,b,c in itertools.combinations(Vl,3):
                if b in adj[a] and c in adj[a] and c in adj[b]:
                    tri_total+=1
                    if frozenset((a,b,c)) in tights:
                        tri_single+=1
                    else:
                        tri_multi+=1
                        if len(multi_examples)<8:
                            # find the cuts realizing each edge
                            cuts_ab=[sorted(C) for C in tights if a in C and b in C]
                            cuts_bc=[sorted(C) for C in tights if b in C and c in C]
                            cuts_ac=[sorted(C) for C in tights if a in C and c in C]
                            multi_examples.append((n,arcs,(a,b,c),cuts_ab,cuts_bc,cuts_ac))
            # max clique (brute, small)
            def bk(R,P,X,best):
                if not P and not X: return max(best,len(R))
                for v in list(P):
                    best=bk(R|{v},P&adj[v],X&adj[v],best)
                    P=P-{v}; X=X|{v}
                return best
            mc=bk(set(),set(Vl),set(),0)
            maxclique=max(maxclique,mc)
    print(f"n<= {nmax}: conflict graphs checked {checked}")
    print(f"  triangles total: {tri_total}")
    print(f"  realized as a SINGLE tight cut: {tri_single}")
    print(f"  NOT a single tight cut (spread): {tri_multi}")
    print(f"  max clique omega over all: {maxclique}")
    if multi_examples:
        print("  spread-triangle examples (triangle not a single cut):")
        for n,arcs,t,ab,bc,ac in multi_examples:
            print(f"   n={n} tri={t} cuts_ab={ab} cuts_bc={bc} cuts_ac={ac} arcs={arcs}")

if __name__=='__main__':
    run(int(sys.argv[1]) if len(sys.argv)>1 else 6)
