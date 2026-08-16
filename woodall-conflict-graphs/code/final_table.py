"""Final classification table over the cached unique conflict graphs, weighted
by census multiplicity. Also: perfectly-orderable, line-graph-of-bipartite,
max even-hole length, omega distribution."""
import itertools
from collections import Counter
import networkx as nx
from graphclass import (is_comparability, is_cocomparability, holes, has_C4)
from perforder_cached import perfectly_orderable
from test_linegraph import has_claw, is_line_of_bipartite

def load(path='results/uniques_n7.tsv'):
    out=[]
    for line in open(path):
        p=line.split('\t'); G=nx.from_graph6_bytes(p[0].encode())
        out.append((G,int(p[1])))
    return out

def omega(G):
    return max((len(c) for c in nx.find_cliques(G)), default=0)

def main():
    data=load()
    keys=['chordal','interval','comparability','cocomparability',
          'weakly_chordal','perfectly_orderable','line_of_bipartite',
          'claw_free','has_C4','perfect']
    u=Counter(); w=Counter()
    omega_dist=Counter(); evenhole=Counter(); maxn=0
    for G,mult in data:
        maxn=max(maxn,G.number_of_nodes())
        ch=nx.is_chordal(G); comp=is_comparability(G); cocomp=is_cocomparability(G)
        po=perfectly_orderable(G) not in (None,'UNKNOWN')
        claw=has_claw(G) is None
        isl,bip,_=is_line_of_bipartite(G); lob=isl and bip
        Gc=nx.complement(G)
        wc = (not holes(G,range(5,G.number_of_nodes()+1))) and (not holes(Gc,range(5,G.number_of_nodes()+1)))
        c4=has_C4(G)
        vals={'chordal':ch,'interval':ch and cocomp,'comparability':comp,
              'cocomparability':cocomp,'weakly_chordal':wc,
              'perfectly_orderable':po,'line_of_bipartite':lob,'claw_free':claw,
              'has_C4':c4,'perfect':True}
        for k in keys:
            if vals[k]: u[k]+=1; w[k]+=mult
        omega_dist[omega(G)]+=mult
        eh=holes(G,range(6,G.number_of_nodes()+1,2))  # even holes >=6
        evenhole[max(eh) if eh else 0]+=mult
    tot_u=len(data); tot_w=sum(m for _,m in data)
    print(f"unique conflict graphs (>=4 verts, n<=7): {tot_u}  weighted DAG instances: {tot_w}")
    print(f"max conflict-graph vertices: {maxn}\n")
    print(f"{'class':22}{'#unique':>9}{'%uniq':>7}{'#weighted':>12}{'%wtd':>7}")
    for k in keys:
        print(f"{k:22}{u[k]:>9}{100*u[k]/tot_u:>7.1f}{w[k]:>12}{100*w[k]/tot_w:>7.1f}")
    print(f"\nomega distribution (weighted): {dict(sorted(omega_dist.items()))}")
    print(f"max even-hole length distribution (weighted, 0=none): {dict(sorted(evenhole.items()))}")

if __name__=='__main__':
    main()
