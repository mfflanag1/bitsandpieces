"""
Hypothesis: every tau=3 size-3 min-cut conflict graph is a LINE GRAPH OF A
BIPARTITE graph (equivalently: perfect line graph).  Such graphs are perfect
with chi=omega=Delta(root).  Test on the census.

Tests per unique conflict graph G:
  - claw-free?                (necessary for line graph)
  - is a line graph?          (nx.inverse_line_graph exists)
  - if line graph, is the root graph bipartite?
  - K33-rook / rook structure noted.
Also test the natural Krausz partition: is every vertex (arc) covered by <=2
maximal cliques, each clique = a tight cut or a shared-arc bundle?  (line graph
iff edges partition into cliques with each vertex in <=2).
"""
import sys, itertools
from collections import defaultdict, Counter
import networkx as nx
from verifier import Digraph, min_dicut, all_dicuts
from tau3_theory import cut_size_profile, conflict_graph_size3
from graphclass import to_nx

def has_claw(G):
    for v in G.nodes():
        nb = list(G.neighbors(v))
        for trio in itertools.combinations(nb, 3):
            a,b,c = trio
            if not G.has_edge(a,b) and not G.has_edge(a,c) and not G.has_edge(b,c):
                return (v,a,b,c)
    return None

def is_line_of_bipartite(G):
    """Return (is_line, root_is_bipartite, root). Handles disconnected by comps."""
    if G.number_of_nodes()==0:
        return True, True, None
    # inverse_line_graph needs connected graph; process components
    ok=True; bip=True
    for comp in nx.connected_components(G):
        H=G.subgraph(comp).copy()
        if H.number_of_nodes()==1:
            continue
        try:
            R=nx.inverse_line_graph(H)
        except nx.NetworkXError:
            return False, False, None
        if not nx.is_bipartite(R):
            bip=False
    return ok, bip, None

def census(nmin,nmax,minverts=4):
    buckets=defaultdict(list); uniq=[]; counts=[]
    for n in range(nmin,nmax+1):
        slots=[(i,j) for i in range(n) for j in range(i+1,n)]
        for mask in range(1<<len(slots)):
            arcs=[slots[k] for k in range(len(slots)) if (mask>>k)&1]
            if len(arcs)<3: continue
            D=Digraph(n,arcs)
            tau,_=min_dicut(D)
            if tau==float('inf') or tau!=3: continue
            dc=all_dicuts(D); prof,mins=cut_size_profile(D,dc)
            V,adj,tri=conflict_graph_size3(mins)
            if len(V)<minverts: continue
            G=to_nx(V,adj)
            key=(G.number_of_nodes(),G.number_of_edges(),nx.weisfeiler_lehman_graph_hash(G))
            found=None
            for idx in buckets[key]:
                if nx.is_isomorphic(uniq[idx],G): found=idx; break
            if found is None:
                buckets[key].append(len(uniq)); uniq.append(G); counts.append(1)
            else: counts[found]+=1
    return uniq,counts

def main():
    nmin=int(sys.argv[1]) if len(sys.argv)>1 else 4
    nmax=int(sys.argv[2]) if len(sys.argv)>2 else 6
    uniq,counts=census(nmin,nmax)
    n_claw=0; n_notline=0; n_line_nonbip=0; n_line_bip=0
    examples_claw=[]; examples_notline=[]
    for G,mult in zip(uniq,counts):
        cl=has_claw(G)
        if cl is not None:
            n_claw+=1
            if len(examples_claw)<5: examples_claw.append((G,mult,cl))
            continue
        isl,bip,_=is_line_of_bipartite(G)
        if not isl:
            n_notline+=1
            if len(examples_notline)<5: examples_notline.append((G,mult))
        elif not bip:
            n_line_nonbip+=1
        else:
            n_line_bip+=1
    print(f"=== line-graph-of-bipartite test, census n={nmin}..{nmax} ===")
    print(f"unique conflict graphs: {len(uniq)}")
    print(f"  with a CLAW (=> NOT a line graph): {n_claw}")
    print(f"  claw-free but NOT a line graph:    {n_notline}")
    print(f"  line graph, root NON-bipartite:    {n_line_nonbip}")
    print(f"  LINE GRAPH OF BIPARTITE:           {n_line_bip}")
    for G,mult,cl in examples_claw:
        print(f"   CLAW example mult={mult} claw={cl} n={G.number_of_nodes()} "
              f"edges={sorted(tuple(sorted(e)) for e in G.edges())}")
    for G,mult in examples_notline:
        print(f"   NOTLINE example mult={mult} n={G.number_of_nodes()} "
              f"edges={sorted(tuple(sorted(e)) for e in G.edges())}")

if __name__=='__main__':
    main()
