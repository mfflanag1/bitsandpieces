"""
Targeted hunt for a tau=3 Woodall counterexample via the conflict-graph
reduction.  We look for a DAG whose size-3 minimal-dicut CONFLICT GRAPH has
chromatic number >= 4 (the "obstruction"), because for the all-size-3 class
that is exactly equivalent to failure of 3 disjoint dijoins.

Two obstruction witnesses of interest:
  * K4 pattern: 4 arcs whose four 3-subsets are all dicuts.  (chi=4, cleanest.)
  * any chi>=4 conflict graph (odd wheels W5/W7, K4, Moser-like), even when
    some minimal cuts exceed size 3 -- then we fall back to the SAT packer,
    which is exact regardless of cut sizes.

Every packing failure is confirmed with the independent ILP.  Random +
structured DAG generation up to n~14; multigraph (parallel-arc) variants too,
since those simulate capacities and enlarge the reachable cut families.
"""

import random
from itertools import combinations
from verifier import (Digraph, min_dicut, all_dicuts, pack_exists,
                      pack_exists_ilp)
from tau3_theory import (minimal_dicuts, cut_size_profile,
                         conflict_graph_size3, chromatic_le_3,
                         has_k4_pattern, analyze)


def report_hit(tag, D, dc):
    r = analyze(D, dc)
    print(f"\n*** HIT [{tag}] n={D.n} m={D.m} tau={r['tau']} "
          f"profile={r['profile']}")
    print(f"    chrom_le3={r['chrom_le3']} pack3(SAT)={r['pack3']} "
          f"k4={r['k4_pattern']}")
    print(f"    arcs={list(D.arcs)}")
    return r


def check(D, hits):
    """Analyze one DAG; record anything interesting; confirm packfails w/ ILP."""
    dc = all_dicuts(D)
    tau, _ = min_dicut(D)
    if tau == float('inf') or tau < 3:
        return
    tau = int(tau)
    prof, mins = cut_size_profile(D, dc)
    V, adj, triples = conflict_graph_size3(mins)
    col3 = chromatic_le_3(V, adj)
    k4 = has_k4_pattern(D, dc)
    interesting = (not col3) or (k4 is not None)
    if interesting:
        # is it a genuine packing failure at k=tau? (tau=3 focus)
        pack3 = pack_exists(D, 3, dc)
        if not pack3:
            if not pack_exists_ilp(D, 3, dc):
                r = report_hit("PACKFAIL-CONFIRMED", D, dc)
                hits.append(("PACKFAIL", r))
            else:
                print(f"?? SOLVER DISAGREEMENT arcs={list(D.arcs)}")
        else:
            # chi>=4 or k4 but still packs -> means not all cuts size3 and the
            # larger cuts rescue it; log as near-miss
            r = report_hit("CHROM>=4-but-packs (near-miss)", D, dc)
            hits.append(("NEARMISS", r))


def rand_dag(n, p, mult, rng):
    arcs = []
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < p:
                for _ in range(rng.randint(1, mult)):
                    arcs.append((i, j))
    return Digraph(n, arcs)


def random_hunt(n_lo, n_hi, trials, mult=1, seed=0):
    rng = random.Random(seed)
    hits = []
    tested = 0
    for t in range(trials):
        n = rng.randint(n_lo, n_hi)
        p = rng.uniform(0.35, 0.8)
        D = rand_dag(n, p, mult, rng)
        if D.m < 3:
            continue
        tau, _ = min_dicut(D)
        if tau == float('inf') or tau < 3:
            continue
        tested += 1
        check(D, hits)
        if t and t % 20000 == 0:
            print(f"  ...{t} trials, {tested} tau>=3 tested, {len(hits)} hits")
    return tested, hits


if __name__ == "__main__":
    import sys
    mode = sys.argv[1] if len(sys.argv) > 1 else "rand"
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    if mode == "rand":
        tested, hits = random_hunt(6, 12, 60000, mult=1, seed=seed)
        print(f"\nsimple: tested {tested} tau>=3 DAGs; {len(hits)} hits")
    elif mode == "multi":
        tested, hits = random_hunt(5, 10, 40000, mult=3, seed=seed)
        print(f"\nmulti: tested {tested} tau>=3 DAGs; {len(hits)} hits")
