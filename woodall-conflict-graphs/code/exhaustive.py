"""
Exhaustive search over ALL simple DAGs on n vertices (complete for small n).

Every DAG has a topological order; relabel vertices 0<1<...<n-1 in that order
so every arc goes forward (i->j, i<j).  Enumerating all subsets of the C(n,2)
forward slots therefore covers every DAG up to isomorphism.  (Isomorphic
duplicates are fine -- completeness, not efficiency, is the point.)

Combined with the reductions in search.py (WLOG DAG; tau=2 proven), a complete
sweep of tau>=3 DAGs that all pack is a rigorous verification that no unit
Woodall counterexample exists at that size.

Optional multiplicity: also test parallel-arc multigraphs (capacitated
simulation) by allowing each present slot to carry 1..M copies.
"""

import itertools
import sys
from verifier import Digraph, min_dicut, all_dicuts, pack_exists, pack_exists_ilp, nu


def all_forward_slots(n):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def exhaustive_simple(n, verbose_every=200000):
    slots = all_forward_slots(n)
    S = len(slots)
    tested = tau_ge3 = near = cex = 0
    count = 0
    for mask in range(1 << S):
        count += 1
        arcs = [slots[k] for k in range(S) if (mask >> k) & 1]
        if len(arcs) < 3:
            continue
        D = Digraph(n, arcs)
        tau, _ = min_dicut(D)
        if tau == float('inf') or tau < 3:
            continue
        tested += 1
        dc = all_dicuts(D)
        tau = int(tau)
        if not pack_exists(D, tau, dc):
            # verify independently
            if not pack_exists_ilp(D, tau, dc):
                cex += 1
                print(f"!!! COUNTEREXAMPLE n={n} arcs={arcs} tau={tau} "
                      f"nu={nu(D, dc)}")
            else:
                print(f"?? solver disagreement n={n} arcs={arcs}")
        tau_ge3 += 1
        if verbose_every and count % verbose_every == 0:
            print(f"  ... {count}/{1<<S} masks, tau>=3 so far {tau_ge3}, cex {cex}")
    return {"n": n, "masks": 1 << S, "tau_ge3": tau_ge3, "cex": cex}


def exhaustive_multi(n, M, sample=None, seed=0):
    """Slots present get multiplicity 1..M.  Full enumeration explodes, so
    optionally sample `sample` random multiplicity assignments over present
    slots for each simple skeleton with tau_underlying reachable."""
    import random
    rng = random.Random(seed)
    slots = all_forward_slots(n)
    S = len(slots)
    tested = cex = near = 0
    for mask in range(1 << S):
        present = [slots[k] for k in range(S) if (mask >> k) & 1]
        if len(present) < 3:
            continue
        # multiplicity assignments
        if sample is None:
            assigns = itertools.product(range(1, M + 1), repeat=len(present))
        else:
            assigns = (tuple(rng.randint(1, M) for _ in present)
                       for _ in range(sample))
        for mult in assigns:
            arcs = []
            for (a, mlt) in zip(present, mult):
                arcs.extend([a] * mlt)
            D = Digraph(n, arcs)
            tau, _ = min_dicut(D)
            if tau == float('inf') or tau < 3:
                continue
            tested += 1
            dc = all_dicuts(D)
            if not pack_exists(D, int(tau), dc):
                if not pack_exists_ilp(D, int(tau), dc):
                    cex += 1
                    print(f"!!! MULTI COUNTEREXAMPLE n={n} arcs={arcs} tau={int(tau)}")
    return {"n": n, "M": M, "tested": tested, "cex": cex}


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    print(f"=== exhaustive simple DAGs n={n} ===")
    r = exhaustive_simple(n)
    print("RESULT", r)
