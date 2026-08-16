"""
DAG-level structural probe of the tau=3 size-3 min-cut conflict graph.

Keeps the arc -> lattice-interval data so we can test candidate vertex orders
for the perfect-order property (Chvatal): an order < on V(G) is a PERFECT ORDER
iff there is no induced P4  a-b-c-d  (edges ab,bc,cd; non-edges ac,bd,ad) with
a<b and d<c.  A graph with a perfect order is perfectly orderable, hence perfect.

For each arc e=(u,v):
  D(u)   = smallest down-set containing u  = in-closure of u (u and all its
           ancestors).           left endpoint of the lattice interval.
  V-U(v) = largest down-set excluding v    = V minus (v and all descendants).
           right endpoint.
Candidate orders are keyed by these.
"""

import itertools
from itertools import combinations
from verifier import Digraph, min_dicut, all_dicuts
from tau3_theory import cut_size_profile, conflict_graph_size3


def closures(D):
    """in-closure (ancestors incl self) and out-closure (descendants incl self)."""
    anc = [set([v]) for v in range(D.n)]
    desc = [set([v]) for v in range(D.n)]
    # arcs are topological (u<v in our generators) but don't assume; do fixpoint
    changed = True
    while changed:
        changed = False
        for (u, v) in D.arcs:
            if not anc[u] <= anc[v]:
                anc[v] |= anc[u]; changed = True
            if not desc[v] <= desc[u]:
                desc[u] |= desc[v]; changed = True
    return anc, desc


def conflict_with_order_data(D):
    tau, _ = min_dicut(D)
    if tau == float('inf') or tau != 3:
        return None
    dc = all_dicuts(D)
    prof, mins = cut_size_profile(D, dc)
    V, adj, tri = conflict_graph_size3(mins)
    if len(V) < 4:
        return None
    anc, desc = closures(D)
    n = D.n
    allV = set(range(n))
    # per-arc endpoints as frozensets (down-sets)
    Du = {}       # left endpoint
    VmUv = {}     # right endpoint
    for a in V:
        (u, v) = D.arcs[a]
        Du[a] = frozenset(anc[u])
        VmUv[a] = frozenset(allV - desc[v])
    return {
        "V": V, "adj": adj, "arcs": D.arcs, "n": n,
        "Du": Du, "VmUv": VmUv, "prof": dict(prof),
        "allsize3": set(prof.keys()) == {3},
    }


def is_perfect_order(V, adj, rank):
    """rank: dict v->comparable key (total order via key then id). True iff no
    P4 obstruction."""
    Vl = list(V)
    key = {v: (rank[v], v) for v in Vl}
    # enumerate induced P4s: choose ordered (a,b,c,d) with edges ab,bc,cd and
    # non-edges ac,bd,ad.  Check obstruction a<b and d<c.
    adjs = {v: adj.get(v, set()) for v in Vl}
    for b, c in combinations(Vl, 2):
        if c not in adjs[b]:
            continue
        # a adjacent to b, not to c; d adjacent to c, not to b; a!=d, a not adj d
        A = [a for a in adjs[b] if a != c and a not in adjs[c]]
        Dd = [d for d in adjs[c] if d != b and d not in adjs[b]]
        for a in A:
            for d in Dd:
                if a == d or d in adjs[a]:
                    continue
                # induced P4 a-b-c-d
                ka, kb, kc, kd = key[a], key[b], key[c], key[d]
                if (ka < kb) and (kd < kc):
                    return False, (a, b, c, d)
                # P4 is symmetric: also d-c-b-a with the same vertices; the
                # obstruction condition is symmetric under reversal, so this
                # single check per (a,b,c,d) with the ordered roles suffices
                # because we also generate the reversed labelling when we swap
                # roles of (b,c). To be safe check the reverse orientation too:
                if (kd < kc) and (ka < kb):
                    return False, (a, b, c, d)
    return True, None


def lattice_linext(D):
    """A fixed linear extension of the down-set lattice: order down-sets by
    (size, sorted tuple).  Returns dict frozenset->rank."""
    ds = list(sources_including_trivial(D))
    ds.sort(key=lambda S: (len(S), sorted(S)))
    return {S: i for i, S in enumerate(ds)}


def sources_including_trivial(D):
    from verifier import sources
    yield frozenset()
    for S in sources(D):
        yield S
    yield frozenset(range(D.n))


# candidate order keys on arcs -----------------------------------------------

def candidate_orders(info):
    V = info["V"]; arcs = info["arcs"]; n = info["n"]
    Du = info["Du"]; VmUv = info["VmUv"]
    tails = {a: arcs[a][0] for a in V}
    heads = {a: arcs[a][1] for a in V}
    orders = {}
    orders["tail_head"]  = {a: (tails[a], heads[a]) for a in V}
    orders["head_tail"]  = {a: (heads[a], tails[a]) for a in V}
    orders["negtail_head"] = {a: (-tails[a], heads[a]) for a in V}
    orders["Du_size"]    = {a: (len(Du[a]), sorted(Du[a])) for a in V}
    orders["VmUv_size"]  = {a: (len(VmUv[a]), sorted(VmUv[a])) for a in V}
    orders["left_endpoint"] = {a: (sorted(Du[a]),) for a in V}
    orders["right_endpoint"] = {a: (sorted(VmUv[a]),) for a in V}
    # interval "length" = distance between endpoints in lattice
    orders["ivlen"] = {a: (len(VmUv[a]) - len(Du[a]), sorted(Du[a])) for a in V}
    return orders
