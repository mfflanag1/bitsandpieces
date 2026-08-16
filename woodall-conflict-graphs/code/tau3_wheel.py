"""
Odd-wheel targeted hunt.  An odd wheel W_{2k+1} in the size-3 min-cut conflict
graph is a chi>=4 obstruction with NO K4, so the K4 no-go does not cover it.
A realized W5 at tau=3 (size-3-pure) would BE a Woodall counterexample.

Prerequisite for any wheel: a "hub" arc H lying in >=3 size-3 min-cuts whose
other arcs form a cycle.  We bias generation to manufacture high hub-degree:
a near-source s with many forward fans into a shared sink region, so many
down-sets separate s-side from t-side with size-3 cuts through a common arc.

Also: for any DAG we report the conflict graph's chromatic number, clique
number, and the maximum arc cut-degree (how many size-3 min-cuts share one arc).
Any chi>=4 is confirmed against the exact SAT/ILP packer.
"""

import random
from itertools import combinations
from verifier import (Digraph, min_dicut, all_dicuts, pack_exists,
                      pack_exists_ilp)
from tau3_theory import (cut_size_profile, conflict_graph_size3,
                         chromatic_le_3, analyze)


def clique_number(V, adj):
    best = 0
    Vl = list(V)

    def bk(R, P, X):
        nonlocal best
        if not P and not X:
            best = max(best, len(R)); return
        for v in list(P):
            bk(R | {v}, P & adj.get(v, set()), X & adj.get(v, set()))
            P = P - {v}; X = X | {v}
    bk(set(), set(Vl), set())
    return best


def arc_cutdeg(mins):
    from collections import Counter
    c = Counter()
    for C in mins:
        if len(C) == 3:
            for a in C:
                c[a] += 1
    return (max(c.values()) if c else 0)


def scan(D, stats, hits):
    tau, _ = min_dicut(D)
    if tau == float('inf') or tau < 3:
        return
    dc = all_dicuts(D)
    prof, mins = cut_size_profile(D, dc)
    V, adj, tri = conflict_graph_size3(mins)
    if not V:
        return
    stats["tested"] += 1
    d = arc_cutdeg(mins)
    stats["max_cutdeg"] = max(stats["max_cutdeg"], d)
    w = clique_number(V, adj)
    stats["max_omega"] = max(stats["max_omega"], w)
    if not chromatic_le_3(V, adj):
        stats["chrom_ge4"] += 1
        pack3 = pack_exists(D, 3, dc)
        confirmed = (not pack3) and (not pack_exists_ilp(D, 3, dc))
        print(f"\n*** CHI>=4 conflict graph  n={D.n} tau={int(tau)} "
              f"profile={dict(prof)} omega={w} cutdeg={d} pack3={pack3} "
              f"confirmed_counterexample={confirmed}")
        print(f"    arcs={list(D.arcs)}")
        hits.append((D.n, list(D.arcs), confirmed))


def gen_hub(n, rng):
    """Bias toward a high hub-degree arc: layered fan s -> mids -> t plus a
    dedicated hub arc, random extra forward arcs to reach tau=3."""
    arcs = []
    s, t = 0, n - 1
    mids = list(range(1, n - 1))
    # hub arc
    arcs.append((s, t))
    # fans creating many size-3 separations through (s,t)
    for m in mids:
        if rng.random() < 0.7:
            arcs.append((s, m))
        if rng.random() < 0.7:
            arcs.append((m, t))
    # random forward chords among mids
    for a, b in combinations(mids, 2):
        if rng.random() < rng.uniform(0.2, 0.6):
            arcs.append((a, b))
    # occasional parallels to nudge cut sizes
    if rng.random() < 0.3 and arcs:
        arcs.append(rng.choice(arcs))
    return Digraph(n, arcs)


def gen_cyclic(n, rng):
    """A near-cyclic layered 'necklace' of triangles sharing one arc: build a
    prism-like DAG and add a spine arc meant to be the hub."""
    arcs = []
    k = max(3, (n - 2))
    s, t = 0, n - 1
    arcs.append((s, t))                       # hub
    ring = list(range(1, n - 1))
    for idx, v in enumerate(ring):
        arcs.append((s, v))
        arcs.append((v, t))
        w = ring[(idx + 1) % len(ring)]
        if v < w:
            arcs.append((v, w))
        else:
            arcs.append((w, v))
    return Digraph(n, arcs)


def run(seed=0, trials=40000):
    rng = random.Random(seed)
    stats = {"tested": 0, "chrom_ge4": 0, "max_omega": 0, "max_cutdeg": 0}
    hits = []
    for t in range(trials):
        n = rng.randint(6, 12)
        gen = rng.choice([gen_hub, gen_cyclic])
        D = gen(n, rng)
        if D.m < 3:
            continue
        scan(D, stats, hits)
        if t and t % 10000 == 0:
            print(f"  ...{t} trials  {stats}")
    return stats, hits


if __name__ == "__main__":
    import sys
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    stats, hits = run(seed)
    print(f"\nseed {seed}: {stats}")
    print(f"chi>=4 hits: {len(hits)}  confirmed counterexamples: "
          f"{sum(1 for h in hits if h[2])}")
