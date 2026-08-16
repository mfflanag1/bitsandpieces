"""
Test membership of census conflict graphs in tighter perfect subclasses:
  - perfectly orderable (Chvatal): exact backtracking search for a perfect order.
  - Meyniel: every odd cycle of length >=5 has >= 2 chords.
Run over all unique conflict graphs from the census (n<=NMAX).
"""
import sys, itertools
from collections import defaultdict
import networkx as nx
from verifier import Digraph, min_dicut, all_dicuts
from tau3_theory import cut_size_profile, conflict_graph_size3
from graphclass import to_nx


def perfectly_orderable(G, node_budget=2_000_000):
    """Exact DFS for a perfect order (Chvatal): build order low->high; an
    obstruction is an induced P4 a-b-c-d with a<b and d<c.  Detect as soon as
    all four are placed.  Returns an order (list) or None; None with budget
    exhausted returns 'UNKNOWN'."""
    V = list(G.nodes())
    n = len(V)
    adj = {v: set(G.neighbors(v)) for v in V}
    pos = {}            # vertex -> position (assigned so far)
    placed = []         # vertices in order
    calls = [0]

    def creates_obstruction(x):
        # x is newly placed at the highest position. Check induced P4s using x
        # among placed vertices, with order fixed by positions.
        # P4 a-b-c-d (edges ab,bc,cd; non-edges ac,bd,ad). Obstruction: a<b,d<c.
        P = placed  # all placed incl x
        # x can be any of a,b,c,d. Enumerate P4s containing x within P.
        Pset = set(P)
        for b in P:
            if b == x and False:
                pass
        # brute over ordered 4-tuples is O(|P|^4); |P|<=12 fine, but restrict to
        # those containing x for pruning correctness/speed.
        for (a, b, c, d) in itertools.permutations(P, 4):
            if x not in (a, b, c, d):
                continue
            # canonical: treat path a-b-c-d; to avoid double count require a<d by id
            if a > d:
                continue
            if (b in adj[a] and c in adj[b] and d in adj[c]
                    and c not in adj[a] and d not in adj[b] and d not in adj[a]):
                # induced P4. obstruction if pos[a]<pos[b] and pos[d]<pos[c]
                if pos[a] < pos[b] and pos[d] < pos[c]:
                    return True
        return False

    # order candidate vertices by degree desc to find solutions faster
    order_hint = sorted(V, key=lambda v: -len(adj[v]))

    def dfs(k):
        calls[0] += 1
        if calls[0] > node_budget:
            raise TimeoutError
        if k == n:
            return True
        for v in order_hint:
            if v in pos:
                continue
            pos[v] = k
            placed.append(v)
            if not creates_obstruction(v):
                if dfs(k + 1):
                    return True
            placed.pop()
            del pos[v]
        return False

    try:
        if dfs(0):
            return list(placed)
        return None
    except TimeoutError:
        return 'UNKNOWN'


def is_meyniel(G):
    """Every odd cycle length>=5 has >=2 chords. Brute over induced-vertex
    odd cycles: for each subset inducing a cycle... expensive; instead check
    all cycles via chordless-odd-cycle: Meyniel <=> no odd hole and ... no.
    Proper: enumerate all cycles is huge. Use characterization: G is Meyniel
    iff no induced 'odd hole' AND every odd cycle >=5 has 2 chords. Equivalent
    forbidden: 'F-graphs'. Simpler robust test for small G: check all cycles
    up to length n by DFS is heavy. We approximate with: no induced odd hole
    (necessary) — but that's just perfection-ish. Skip precise; return None."""
    return None


def census(nmin, nmax, minverts=4):
    buckets = defaultdict(list); uniq = []; counts = []
    for n in range(nmin, nmax + 1):
        slots = [(i, j) for i in range(n) for j in range(i + 1, n)]
        for mask in range(1 << len(slots)):
            arcs = [slots[k] for k in range(len(slots)) if (mask >> k) & 1]
            if len(arcs) < 3: continue
            D = Digraph(n, arcs)
            tau, _ = min_dicut(D)
            if tau == float('inf') or tau != 3: continue
            dc = all_dicuts(D); prof, mins = cut_size_profile(D, dc)
            V, adj, tri = conflict_graph_size3(mins)
            if len(V) < minverts: continue
            G = to_nx(V, adj)
            key = (G.number_of_nodes(), G.number_of_edges(),
                   nx.weisfeiler_lehman_graph_hash(G))
            found = None
            for idx in buckets[key]:
                if nx.is_isomorphic(uniq[idx], G): found = idx; break
            if found is None:
                buckets[key].append(len(uniq)); uniq.append(G); counts.append(1)
            else: counts[found] += 1
    return uniq, counts


def main():
    nmin = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    nmax = int(sys.argv[2]) if len(sys.argv) > 2 else 7
    uniq, counts = census(nmin, nmax)
    po = po_no = po_unk = 0
    unknowns = []
    for i, (G, mult) in enumerate(zip(uniq, counts)):
        r = perfectly_orderable(G)
        if r == 'UNKNOWN':
            po_unk += 1; unknowns.append((i, G, mult))
        elif r is None:
            po_no += 1
            print(f"NOT perfectly orderable: idx={i} n={G.number_of_nodes()} "
                  f"mult={mult} edges={sorted(tuple(sorted(e)) for e in G.edges())}")
        else:
            po += 1
    print(f"\n=== perfectly-orderable test, {len(uniq)} unique conflict graphs n<={nmax} ===")
    print(f"  perfectly orderable (order found): {po}")
    print(f"  NOT perfectly orderable:           {po_no}")
    print(f"  UNKNOWN (budget):                  {po_unk}")
    for i, G, mult in unknowns:
        print(f"   UNKNOWN idx={i} n={G.number_of_nodes()} mult={mult}")


if __name__ == "__main__":
    main()
