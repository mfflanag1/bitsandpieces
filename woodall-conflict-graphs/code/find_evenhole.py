"""Find a tau=3 DAG whose size-3 conflict graph has an induced EVEN hole
(C4/C6...) or is not weakly chordal, and dump full structure."""
import itertools
import networkx as nx
from verifier import Digraph, min_dicut, all_dicuts
from tau3_theory import cut_size_profile, conflict_graph_size3
from graphclass import to_nx, holes, is_weakly_chordal

def find(nmax=6, want='C6'):
    for n in range(4, nmax+1):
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
            G=to_nx(V,adj)
            Gc=nx.complement(G)
            hs=holes(G, range(5, G.number_of_nodes()+1))
            ahs=holes(Gc, range(5, G.number_of_nodes()+1))
            if hs or ahs:
                print(f"n={n} arcs={arcs}")
                print(f"  cut profile={dict(prof)}  #tight_triples={len(tri)}")
                print(f"  conflict V(arcs idx)={sorted(V)}  edges={sorted(tuple(sorted(e)) for e in G.edges())}")
                print(f"  holes(len>=5) in G: {sorted(hs)}   antiholes: {sorted(ahs)}")
                # dump the size-3 tight down-sets and their cuts
                print("  size-3 cuts (arc idx -> arc):")
                for a in sorted(V):
                    print(f"    arc {a} = {D.arcs[a]}")
                for C in [c for c in mins if len(c)==3]:
                    print(f"    tight cut {sorted(C)} = {[D.arcs[a] for a in sorted(C)]}")
                return D, G, prof
    print("none found")
    return None

if __name__=='__main__':
    find()
