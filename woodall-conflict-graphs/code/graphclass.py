"""
Perfect-subclass membership tests for small graphs, used to classify the
tau=3 size-3 min-cut conflict-graph census.

Graphs are passed as (V, adj) with adj: dict v -> set(neighbors), or as a
networkx Graph.  All tests are exact and meant for tiny graphs.

Classes tested:
  chordal          : no induced cycle >= 4          (nx.is_chordal)
  comparability    : has a transitive orientation   (Golumbic Gamma-forcing)
  co-comparability : complement is comparability
  interval         : chordal AND co-comparability    (Gilmore-Hoffman)
  weakly_chordal   : no induced hole/antihole >= 5
  distance_hered.  : no induced house/hole>=5/domino/gem (forbidden set)
"""

import itertools
import networkx as nx


def to_nx(V, adj):
    G = nx.Graph()
    G.add_nodes_from(V)
    for v in V:
        for u in adj.get(v, ()):  # each edge added twice, fine
            G.add_edge(v, u)
    return G


# ---------------------------------------------------------------------------
# comparability: transitive orientation via Golumbic's Gamma-forcing.
# G is a comparability graph  <=>  no implication class of a directed edge
# contains both (a,b) and (b,a).
# ---------------------------------------------------------------------------

def is_comparability(G):
    nbr = {v: set(G.neighbors(v)) for v in G.nodes()}
    edges = set()
    for a, b in G.edges():
        edges.add((a, b)); edges.add((b, a))
    # implication-class BFS from each directed edge; detect self-contradiction.
    seen = set()
    for start in edges:
        if start in seen:
            continue
        cls = set()
        stack = [start]
        cls.add(start)
        while stack:
            a, b = stack.pop()
            # (a->b) forces (c->b) for c in N(b), c not in N(a), c != a
            for c in nbr[b]:
                if c != a and c not in nbr[a]:
                    d = (c, b)
                    if d not in cls:
                        cls.add(d); stack.append(d)
            # (a->b) forces (a->d) for d in N(a), d not in N(b), d != b
            for d in nbr[a]:
                if d != b and d not in nbr[b]:
                    e = (a, d)
                    if e not in cls:
                        cls.add(e); stack.append(e)
        # self-contradiction?
        for (a, b) in cls:
            if (b, a) in cls:
                return False
        seen |= cls
    return True


def complement_nx(G):
    return nx.complement(G)


def is_cocomparability(G):
    return is_comparability(nx.complement(G))


def is_interval(G):
    # Gilmore-Hoffman: interval  <=>  chordal and complement is comparability.
    return nx.is_chordal(G) and is_cocomparability(G)


# ---------------------------------------------------------------------------
# holes / antiholes
# ---------------------------------------------------------------------------

def _is_induced_cycle(G, S):
    S = list(S)
    if any(sum(1 for u in G.neighbors(v) if u in set(S)) != 2 for v in S):
        return False
    Sset = set(S)
    start = S[0]; prev = None; cur = start; cnt = 0
    while True:
        nxt = [u for u in G.neighbors(cur) if u in Sset and u != prev]
        if len(nxt) != 1 and cnt > 0:
            return False
        if not nxt:
            return False
        cur, prev = nxt[0], cur; cnt += 1
        if cur == start:
            break
        if cnt > len(S):
            return False
    return cnt == len(S)


def holes(G, lengths):
    """Return set of hole lengths (from `lengths`) that occur as induced cycles."""
    found = set()
    V = list(G.nodes())
    for k in lengths:
        if k > len(V):
            break
        for S in itertools.combinations(V, k):
            if _is_induced_cycle(G, S):
                found.add(k); break
    return found


def has_C4(G):
    return 4 in holes(G, [4])


def is_weakly_chordal(G):
    Gc = nx.complement(G)
    n = G.number_of_nodes()
    hole = holes(G, range(5, n + 1))
    anti = holes(Gc, range(5, n + 1))
    return (not hole) and (not anti)


def is_perfect_brute(G):
    """Perfect via SPGT: no odd hole and no odd antihole."""
    Gc = nx.complement(G)
    n = G.number_of_nodes()
    odd = [k for k in range(5, n + 1, 2)]
    if holes(G, odd):
        return False
    if holes(Gc, odd):
        return False
    return True


def classify(G):
    """Return dict of booleans for each class."""
    ch = nx.is_chordal(G)
    comp = is_comparability(G)
    cocomp = is_cocomparability(G)
    return {
        "n": G.number_of_nodes(),
        "m": G.number_of_edges(),
        "chordal": ch,
        "comparability": comp,
        "cocomparability": cocomp,
        "interval": ch and cocomp,
        "weakly_chordal": is_weakly_chordal(G),
        "has_C4": has_C4(G),
        "perfect": is_perfect_brute(G),
    }
