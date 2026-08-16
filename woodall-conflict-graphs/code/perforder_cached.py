"""Perfectly-orderable test off the cached uniques (fast)."""
import sys, itertools
import networkx as nx

def perfectly_orderable(G, node_budget=5_000_000):
    V=list(G.nodes()); n=len(V)
    adj={v:set(G.neighbors(v)) for v in V}
    # precompute induced P4s (as 4-tuples a-b-c-d, unordered by a<d id)
    P4=[]
    for a,b,c,d in itertools.permutations(V,4):
        if a>d: continue
        if (b in adj[a] and c in adj[b] and d in adj[c]
                and c not in adj[a] and d not in adj[b] and d not in adj[a]):
            P4.append((a,b,c,d))
    pos={}; placed=[]; calls=[0]
    # index P4s by their vertices for pruning
    p4_of={v:[] for v in V}
    for t in P4:
        for v in t: p4_of[v].append(t)
    def bad(x):
        for (a,b,c,d) in p4_of[x]:
            if a in pos and b in pos and c in pos and d in pos:
                if pos[a]<pos[b] and pos[d]<pos[c]:
                    return True
        return False
    hint=sorted(V,key=lambda v:-len(adj[v]))
    def dfs(k):
        calls[0]+=1
        if calls[0]>node_budget: raise TimeoutError
        if k==n: return True
        for v in hint:
            if v in pos: continue
            pos[v]=k; placed.append(v)
            if not bad(v) and dfs(k+1): return True
            placed.pop(); del pos[v]
        return False
    try:
        return list(placed) if dfs(0) else None
    except TimeoutError:
        return 'UNKNOWN'

def main():
    path=sys.argv[1] if len(sys.argv)>1 else 'results/uniques_n7.tsv'
    po=no=unk=0; details=[]
    with open(path) as f:
        for i,line in enumerate(f):
            g6=line.split('\t')[0].strip()
            G=nx.from_graph6_bytes(g6.encode())
            r=perfectly_orderable(G)
            if r=='UNKNOWN': unk+=1; details.append((i,'UNK',G.number_of_nodes()))
            elif r is None: no+=1; details.append((i,'NO',G.number_of_nodes()))
            else: po+=1
    print(f"perfectly-orderable over {po+no+unk} uniques:")
    print(f"  orderable: {po}   NOT: {no}   unknown: {unk}")
    for i,tag,nn in details:
        print(f"   idx={i} {tag} n={nn}")

if __name__=='__main__':
    main()
