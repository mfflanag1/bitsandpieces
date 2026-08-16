"""
Independent, robust perfection check (SPGT) on the cached unique conflict
graphs.  A graph is perfect iff it has no induced odd cycle of length >=5 and
its complement likewise.  Induced C_k test: a vertex subset S induces C_k iff
the induced subgraph is 2-regular AND connected.
Reads results/uniques_n7.tsv (graph6 \t mult \t witness...).
"""
import sys, itertools
import networkx as nx

def induced_odd_hole(G):
    V=list(G.nodes()); adj={v:set(G.neighbors(v)) for v in V}
    for k in range(5, len(V)+1, 2):
        for S in itertools.combinations(V,k):
            Sset=set(S)
            if all(len(adj[v]&Sset)==2 for v in S):
                # 2-regular; check connected (single cycle)
                start=S[0]; seen={start}; stack=[start]
                while stack:
                    x=stack.pop()
                    for y in adj[x]&Sset:
                        if y not in seen: seen.add(y); stack.append(y)
                if len(seen)==k:
                    return S
    return None

def omega(G):
    if G.number_of_nodes()==0: return 0
    return max((len(c) for c in nx.find_cliques(G)), default=0)

def main():
    path=sys.argv[1] if len(sys.argv)>1 else 'results/uniques_n7.tsv'
    total=0; imperfect=0; maxomega=0; maxn=0
    oddhole=0; oddantihole=0
    with open(path) as f:
        for line in f:
            g6=line.split('\t')[0].strip()
            G=nx.from_graph6_bytes(g6.encode())
            total+=1; maxn=max(maxn,G.number_of_nodes())
            w=omega(G); maxomega=max(maxomega,w)
            h=induced_odd_hole(G)
            a=induced_odd_hole(nx.complement(G))
            if h: oddhole+=1
            if a: oddantihole+=1
            if h or a:
                imperfect+=1
                print(f"IMPERFECT n={G.number_of_nodes()} oddhole={h} oddantihole={a is not None}")
    print(f"\nindependent SPGT check on {total} unique conflict graphs")
    print(f"  max vertices: {maxn}   max clique omega: {maxomega}")
    print(f"  with induced ODD HOLE:     {oddhole}")
    print(f"  with induced ODD ANTIHOLE: {oddantihole}")
    print(f"  IMPERFECT: {imperfect}   => all perfect: {imperfect==0}")

if __name__=='__main__':
    main()
