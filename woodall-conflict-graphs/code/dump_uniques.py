"""Compute the unique tau=3 size-3 conflict graphs (n<=NMAX, >=MINVERTS verts)
and cache them as graph6 lines with multiplicity, plus one witness DAG each."""
import sys
from collections import defaultdict
import networkx as nx
from verifier import Digraph, min_dicut, all_dicuts
from tau3_theory import cut_size_profile, conflict_graph_size3
from graphclass import to_nx

def run(nmax, minverts, out):
    buckets=defaultdict(list); uniq=[]; counts=[]; witness=[]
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
            if len(V)<minverts: continue
            G=to_nx(V,adj)
            key=(G.number_of_nodes(),G.number_of_edges(),nx.weisfeiler_lehman_graph_hash(G))
            found=None
            for idx in buckets[key]:
                if nx.is_isomorphic(uniq[idx],G): found=idx; break
            if found is None:
                buckets[key].append(len(uniq)); uniq.append(G); counts.append(1)
                witness.append((n,arcs))
            else: counts[found]+=1
    with open(out,'w') as f:
        for G,c,(wn,warcs) in zip(uniq,counts,witness):
            H=nx.convert_node_labels_to_integers(G)
            g6=nx.to_graph6_bytes(H,header=False).decode().strip()
            f.write(f"{g6}\t{c}\t{wn}\t{warcs}\n")
    print(f"wrote {len(uniq)} uniques to {out}")

if __name__=='__main__':
    nmax=int(sys.argv[1]) if len(sys.argv)>1 else 7
    minverts=int(sys.argv[2]) if len(sys.argv)>2 else 4
    out=sys.argv[3] if len(sys.argv)>3 else 'results/uniques_n7.tsv'
    run(nmax,minverts,out)
