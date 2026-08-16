"""
tau=3 constructive attack: theory tooling.

CORE REDUCTION (worked out in TAU3_REPORT.md).  A down-set of the DAG is a 0/1
vertex labelling x with x_tail >= x_head on every arc (label non-increasing
along arcs).  Its dicut = arcs with x_tail=1, x_head=0 ("descending" arcs).
Dijoins are transversals of the inclusion-MINIMAL dicuts.

A packing of 3 disjoint dijoins = a partial 3-colouring of the arcs so that
every minimal dicut contains all three colours.  For a minimal dicut of size
exactly 3 this forces its three arcs to be RAINBOW (one arc per colour).

REDUCTION (size-3 class): if every inclusion-minimal dicut has size exactly 3,
then 3 disjoint dijoins exist  <=>  the CONFLICT GRAPH G (vertices = arcs in
min-cuts, edge between two arcs sharing a minimal dicut) is properly
3-colourable.  Each min-cut is a triangle in G; a proper 3-colouring makes
every triangle rainbow, i.e. every min-cut colourful, and conversely.

So a Woodall counterexample in this class = a DAG whose size-3 min-cut conflict
graph has chromatic number >= 4.  The simplest witness would be K4: four arcs
a,b,c,d whose four 3-subsets are all dicuts (the "K4 pattern").

This module: minimal dicuts, conflict graph, 3-colourability, and searches for
K4-pattern / chi>=4 realizability, all cross-checked against the SAT packer.
"""

from itertools import combinations, product
from verifier import (Digraph, min_dicut, all_dicuts, pack_exists,
                      pack_exists_ilp, sources, dicut_arcs)


# ----------------------------------------------------------------------------
# minimal dicuts
# ----------------------------------------------------------------------------

def minimal_dicuts(D, dicuts=None):
    """Inclusion-minimal dicuts (as frozensets of arc indices).

    A dijoin must meet every dicut; equivalently every minimal dicut.  Larger
    dicuts are implied, so packing only depends on these.
    """
    if dicuts is None:
        dicuts = all_dicuts(D)
    cuts = sorted(dicuts, key=len)
    minimal = []
    for C in cuts:
        if not any(M <= C for M in minimal):
            minimal.append(C)
    return minimal


def cut_size_profile(D, dicuts=None):
    mins = minimal_dicuts(D, dicuts)
    from collections import Counter
    return Counter(len(C) for C in mins), mins


# ----------------------------------------------------------------------------
# conflict graph on arcs (from minimal dicuts of size 3)
# ----------------------------------------------------------------------------

def conflict_graph_size3(mins):
    """Vertices = arcs appearing in a size-3 minimal dicut.  Edges = pairs of
    arcs that co-occur in some size-3 minimal dicut.  Returns (V, adj).
    """
    V = set()
    adj = {}
    triples = [C for C in mins if len(C) == 3]
    for C in triples:
        for a in C:
            V.add(a)
            adj.setdefault(a, set())
        for a, b in combinations(C, 2):
            adj[a].add(b)
            adj[b].add(a)
    return V, adj, triples


def chromatic_le_3(V, adj):
    """True iff the graph (V,adj) is properly 3-colourable.  Backtracking;
    graphs here are tiny."""
    order = sorted(V, key=lambda v: -len(adj.get(v, ())))
    color = {}

    def bt(i):
        if i == len(order):
            return True
        v = order[i]
        used = {color[u] for u in adj.get(v, ()) if u in color}
        for c in range(3):
            if c not in used:
                color[v] = c
                if bt(i + 1):
                    return True
                del color[v]
        return False

    return bt(0)


# ----------------------------------------------------------------------------
# K4-pattern realizability: 4 arcs whose four 3-subsets are all dicuts
# ----------------------------------------------------------------------------

def has_k4_pattern(D, dicuts=None):
    """Return a 4-arc tuple whose four 3-subsets are ALL dicuts, else None.

    If present (and tau=3) this is an immediate Woodall counterexample.
    """
    if dicuts is None:
        dicuts = all_dicuts(D)
    cutset = set(dicuts)
    # index size-3 cuts for speed
    triples = [C for C in dicuts if len(C) == 3]
    tri_set = set(triples)
    # candidate 4-sets: union of two size-3 cuts sharing 2 arcs gives 4 arcs
    arcs4_candidates = set()
    for C in triples:
        for D_ in triples:
            u = C | D_
            if len(u) == 4:
                arcs4_candidates.add(frozenset(u))
    for four in arcs4_candidates:
        elts = list(four)
        if all(frozenset(t) in tri_set for t in combinations(elts, 3)):
            return tuple(elts)
    return None


# ----------------------------------------------------------------------------
# validation of the reduction + search driver
# ----------------------------------------------------------------------------

def analyze(D, dicuts=None):
    """Full analysis of one DAG.  Returns dict with tau, profile, whether all
    minimal cuts are size 3, conflict-graph 3-colourability, SAT packing at 3,
    K4 pattern, and consistency of the reduction."""
    if dicuts is None:
        dicuts = all_dicuts(D)
    tau, _ = min_dicut(D)
    if tau == float('inf') or tau < 3:
        return None
    tau = int(tau)
    prof, mins = cut_size_profile(D, dicuts)
    all_size3 = set(prof.keys()) == {3}
    V, adj, triples = conflict_graph_size3(mins)
    col3 = chromatic_le_3(V, adj)
    pack3 = pack_exists(D, 3, dicuts)
    k4 = has_k4_pattern(D, dicuts)
    # reduction consistency: for the all-size-3 class, pack3 <=> col3
    reduction_ok = (not all_size3) or (pack3 == col3)
    return {
        "tau": tau, "n": D.n, "m": D.m, "profile": dict(prof),
        "all_size3": all_size3, "chrom_le3": col3, "pack3": pack3,
        "k4_pattern": k4, "reduction_ok": reduction_ok,
        "arcs": list(D.arcs),
    }


def exhaustive_analyze(n, require_all_size3=False, stop_on_hit=True):
    """Sweep all simple DAGs on n vertices in topological labelling."""
    slots = [(i, j) for i in range(n) for j in range(i + 1, n)]
    S = len(slots)
    stats = {"tau3": 0, "all_size3": 0, "chrom_gt3": 0, "packfail": 0,
             "reduction_violations": 0, "k4": 0}
    hits = []
    for mask in range(1 << S):
        arcs = [slots[k] for k in range(S) if (mask >> k) & 1]
        if len(arcs) < 3:
            continue
        D = Digraph(n, arcs)
        dc = all_dicuts(D)
        r = analyze(D, dc)
        if r is None:
            continue
        stats["tau3"] += 1
        if r["all_size3"]:
            stats["all_size3"] += 1
        if not r["chrom_le3"]:
            stats["chrom_gt3"] += 1
        if not r["pack3"]:
            stats["packfail"] += 1
            # independent confirmation
            if not pack_exists_ilp(D, 3, dc):
                hits.append(("PACKFAIL", r))
        if r["k4_pattern"] is not None:
            stats["k4"] += 1
            hits.append(("K4", r))
        if not r["reduction_ok"]:
            stats["reduction_violations"] += 1
            hits.append(("REDUCTION_VIOLATION", r))
        if stop_on_hit and (not r["pack3"] or r["k4_pattern"] is not None):
            # verify immediately
            pass
    return stats, hits


if __name__ == "__main__":
    import sys
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    print(f"=== tau3 theory sweep, simple DAGs n={n} ===")
    stats, hits = exhaustive_analyze(n)
    print("stats:", stats)
    if hits:
        print(f"{len(hits)} notable instances:")
        for tag, r in hits[:20]:
            print(f"  [{tag}] n={r['n']} m={r['m']} profile={r['profile']} "
                  f"chrom_le3={r['chrom_le3']} pack3={r['pack3']} "
                  f"k4={r['k4_pattern']} arcs={r['arcs']}")
    else:
        print("no packing failures, no K4 patterns, no reduction violations.")
