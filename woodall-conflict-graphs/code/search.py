"""
Structured + random search for a unit-capacity Woodall counterexample.

Reductions used (all rigorous):
  * Arcs on directed circuits lie on no dicut (dicuts & dicircuits are
    arc-disjoint), so contracting strong components leaves tau and the packing
    question unchanged.  => WLOG search DAGs.
  * tau=2 is a theorem (2-edge-connectivity).  => only tau>=3 can refute.

A counterexample is a DAG with tau>=3 and nu<tau.  We verify every hit with
two independent solvers (SAT + ILP).

Near-miss instrumentation: for each tau>=3 instance we also run a greedy
sequential packing; instances where greedy < tau but exact == tau localize the
combinatorial difficulty (greedy/LP intuition fails, exact still packs).
"""

import random
import itertools
from verifier import (Digraph, min_dicut, all_dicuts, pack_exists,
                      pack_exists_ilp, nu)


def random_dag(n, p, max_parallel=1, rng=random):
    """Random DAG on 0..n-1 (arcs i->j, i<j), each present w.p. p with
    1..max_parallel copies."""
    arcs = []
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < p:
                for _ in range(rng.randint(1, max_parallel)):
                    arcs.append((i, j))
    return Digraph(n, arcs)


def greedy_pack(D, dicuts):
    """Sequentially peel off dijoins greedily; return count found.
    Each round: build a minimal dijoin from remaining arcs (arcs used once).
    A crude heuristic proxy for 'obvious' packing."""
    remaining = set(range(D.m))
    count = 0
    # capacity all 1 assumed
    while True:
        # try to find a dijoin within `remaining`: it must hit every dicut
        # feasible iff every dicut still has an available arc
        if any(not (c & remaining) for c in dicuts):
            break
        # take a minimal transversal greedily (hitting set heuristic)
        J = set()
        uncovered = list(dicuts)
        avail = set(remaining)
        # greedy set cover: pick arc covering most uncovered dicuts
        while uncovered:
            best_arc, best_cov = None, -1
            for a in avail:
                cov = sum(1 for c in uncovered if a in c)
                if cov > best_cov:
                    best_cov, best_arc = cov, a
            if best_arc is None or best_cov <= 0:
                J = None
                break
            J.add(best_arc)
            avail.discard(best_arc)
            uncovered = [c for c in uncovered if best_arc not in c]
        if J is None:
            break
        remaining -= J
        count += 1
    return count


def analyze(D, verify_hits=True):
    """Return dict with tau, nu, near-miss flag, or None if tau<3."""
    dc = all_dicuts(D)
    if not dc:
        return None
    tau, _ = min_dicut(D)
    if tau == float('inf') or tau < 3:
        return None
    tau = int(tau)
    # exact nu
    packed = pack_exists(D, tau, dc)
    g = greedy_pack(D, dc)
    res = {"tau": tau, "packs": packed, "greedy": g,
           "near_miss": (packed and g < tau)}
    if not packed:
        # candidate counterexample -- verify independently
        ilp = pack_exists_ilp(D, tau, dc)
        res["ilp_packs"] = ilp
        res["nu"] = nu(D, dc)
        res["COUNTEREXAMPLE"] = (not packed) and (not ilp)
        res["arcs"] = list(D.arcs)
        res["n"] = D.n
    return res


def run_random(n_values, trials_per, ps, max_parallel, seed=0):
    rng = random.Random(seed)
    stats = {"tested": 0, "tau_ge3": 0, "near_misses": [], "candidates": [],
             "counterexamples": []}
    for n in n_values:
        for p in ps:
            for _ in range(trials_per):
                D = random_dag(n, p, max_parallel, rng)
                stats["tested"] += 1
                r = analyze(D)
                if r is None:
                    continue
                stats["tau_ge3"] += 1
                if r.get("COUNTEREXAMPLE"):
                    stats["counterexamples"].append((n, p, r))
                    print(f"!!! CANDIDATE COUNTEREXAMPLE n={n} p={p}: {r}")
                elif not r["packs"]:
                    # SAT said no but ILP said yes -> solver disagreement, log
                    stats["candidates"].append((n, p, r))
                    print(f"?? solver disagreement n={n}: {r}")
                if r["near_miss"]:
                    stats["near_misses"].append((n, p, r["tau"], r["greedy"],
                                                 list(D.arcs)))
    return stats


if __name__ == "__main__":
    import sys
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    stats = run_random(
        n_values=[5, 6, 7, 8],
        trials_per=400,
        ps=[0.4, 0.55, 0.7],
        max_parallel=2,
        seed=seed,
    )
    print("\n=== summary ===")
    print("tested:", stats["tested"])
    print("tau>=3 instances:", stats["tau_ge3"])
    print("near-misses (greedy<tau, exact=tau):", len(stats["near_misses"]))
    print("counterexamples:", len(stats["counterexamples"]))
    if stats["near_misses"]:
        nm = stats["near_misses"][0]
        print("example near-miss: tau=%d greedy=%d arcs=%s" % (nm[2], nm[3], nm[4]))
