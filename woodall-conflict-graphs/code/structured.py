"""
Structured search: constructions motivated by the weighted counterexamples.

1. Criticality-guided random search.  A minimal counterexample analogue must be
   'critical': every arc lies in a minimum dicut (else drop/relax it).  We
   generate DAGs, keep only critical tau>=3 ones, and test them -- this focuses
   effort on the only instances that could possibly refute.

2. Gluing (2-sum / series composition) of hard gadgets.  The team-lead's idea:
   glue two near-miss gadgets so shared arcs interfere and exact packing might
   break.  We compose DAGs in series at a min-cut interface.

3. Generalized cyclic-cut ("ring") construction: a directed analogue of the
   Schrijver ring pushed to width 3 (target tau=3), where consecutive size-3
   cuts overlap cyclically to try to force a 3-colouring contradiction.

All hits verified by SAT + ILP independently.
"""

import random, itertools
from verifier import (Digraph, min_dicut, all_dicuts, pack_exists,
                      pack_exists_ilp, nu)


def is_critical(D, dc=None):
    """True iff every arc lies in some minimum dicut."""
    if dc is None:
        dc = all_dicuts(D)
    tau, _ = min_dicut(D)
    if tau == float('inf'):
        return False
    tau = int(tau)
    mincuts = [c for c in dc if sum(D.cap[i] for i in c) == tau]
    covered = set()
    for c in mincuts:
        covered |= set(c)
    return len(covered) == D.m and all(D.cap[i] > 0 for i in range(D.m))


def test(D, tag, hits):
    dc = all_dicuts(D)
    if not dc:
        return None
    tau, _ = min_dicut(D)
    if tau == float('inf') or tau < 3:
        return None
    tau = int(tau)
    if not pack_exists(D, tau, dc):
        if not pack_exists_ilp(D, tau, dc):
            print(f"!!! COUNTEREXAMPLE [{tag}] n={D.n} tau={tau} "
                  f"nu={nu(D,dc)} arcs={list(D.arcs)}")
            hits.append((tag, D.n, tau, list(D.arcs)))
        else:
            print(f"?? disagreement [{tag}] arcs={list(D.arcs)}")
    return tau


# --- 1. criticality-guided random search -------------------------------------

def critical_search(n_values, trials, seed=0):
    rng = random.Random(seed)
    hits = []
    tested = crit = 0
    for _ in range(trials):
        n = rng.choice(n_values)
        p = rng.uniform(0.3, 0.85)
        mp = rng.randint(1, 3)
        arcs = []
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p:
                    for _ in range(rng.randint(1, mp)):
                        arcs.append((i, j))
        if len(arcs) < 3:
            continue
        D = Digraph(n, arcs)
        tau, _ = min_dicut(D)
        if tau == float('inf') or tau < 3:
            continue
        tested += 1
        dc = all_dicuts(D)
        if not is_critical(D, dc):
            continue
        crit += 1
        test(D, "critical", hits)
    return {"tested_tau3": tested, "critical": crit, "hits": hits}


# --- 2. series gluing of gadgets ---------------------------------------------

def series_glue(D1, D2, iface):
    """Identify the last `iface` vertices of D1 with the first `iface`
    vertices of D2 (both taken in topo order).  Produces a DAG."""
    n1, n2 = D1.n, D2.n
    # map D2 vertices: first iface -> last iface of D1, rest -> new ids
    off = n1
    m2 = {}
    for v in range(n2):
        if v < iface:
            m2[v] = n1 - iface + v
        else:
            m2[v] = off
            off += 1
    arcs = list(D1.arcs) + [(m2[u], m2[v]) for (u, v) in D2.arcs]
    return Digraph(off, arcs)


def gluing_search(gadgets, seed=0):
    """Series-glue pairs of gadgets at interfaces 1..2 and test."""
    hits = []
    for A in gadgets:
        for B in gadgets:
            for iface in (1, 2, 3):
                if iface > A.n or iface > B.n:
                    continue
                G = series_glue(A, B, iface)
                if G.n > 13:
                    continue
                test(G, f"glue{iface}", hits)
    return hits


# --- 3. generalized cyclic-cut ring ------------------------------------------

def ring_construction(width, length):
    """`width` parallel directed paths of `length` arcs, layered; plus cross
    (formerly-null) unit arcs connecting layer k of path p to layer k+1 of path
    p+1 (mod width).  A directed acyclic layered 'twisted prism'.  Target: min
    cut = width, cyclic overlap of cuts."""
    # vertices: (p, layer) for p in width, layer in 0..length
    V = {}
    idx = 0
    for layer in range(length + 1):
        for p in range(width):
            V[(p, layer)] = idx
            idx += 1
    arcs = []
    for layer in range(length):
        for p in range(width):
            arcs.append((V[(p, layer)], V[(p, layer + 1)]))          # straight
            arcs.append((V[(p, layer)], V[((p + 1) % width, layer + 1)]))  # cross
    # make it a DAG: cross arcs go forward in layer so acyclic. good.
    return Digraph(idx, arcs)


def twisted_ring(width, length, twist=1):
    """Like ring but only add a single 'twist' cross-arc per layer to create
    odd cyclic dependency (Schrijver-style)."""
    V = {}
    idx = 0
    for layer in range(length + 1):
        for p in range(width):
            V[(p, layer)] = idx
            idx += 1
    arcs = []
    for layer in range(length):
        for p in range(width):
            arcs.append((V[(p, layer)], V[(p, layer + 1)]))
        # one twist cross per layer
        p = layer % width
        arcs.append((V[(p, layer)], V[((p + twist) % width, layer + 1)]))
    return Digraph(idx, arcs)


if __name__ == "__main__":
    import sys
    mode = sys.argv[1] if len(sys.argv) > 1 else "critical"
    hits = []
    if mode == "critical":
        r = critical_search([6, 7, 8, 9, 10, 11, 12], trials=6000,
                            seed=int(sys.argv[2]) if len(sys.argv) > 2 else 0)
        print("critical search:", {k: (v if k != 'hits' else len(v))
                                    for k, v in r.items()})
    elif mode == "ring":
        for w in (3, 4, 5):
            for L in (2, 3, 4, 5, 6):
                for ctor, nm in [(ring_construction, "full"),
                                 (twisted_ring, "twist")]:
                    D = ctor(w, L)
                    if D.n > 20:
                        continue
                    tau, _ = min_dicut(D)
                    t = test(D, f"ring-{nm}-w{w}L{L}", hits)
                    print(f"ring {nm} w={w} L={L} n={D.n} m={D.m} tau={tau}")
        print("ring hits:", len(hits))
