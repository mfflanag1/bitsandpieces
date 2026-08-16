"""TASK 3: is the even-m feasible structure FORCED?

Enumerate EVERY P_m-feasible configuration for even m and test the structural
hypothesis suggested by the genuine realizers:

  (STAR)  there is a set E subseteq Z_m with
              R subseteq {E} u {E u {x} : x notin E} u {E \\ {y} : y in E},
          i.e. every profile of H_m is within Hamming distance 1 of a common
          centre E.

(STAR) alone forces the parity.  Proof: let e_i be a hole arc, cv = {i-1,i}, and
suppose (STAR) holds with centre E.  |T_i| >= 2 and |head_i| = |T_i| - 2, and
both lie in {|E|-1, |E|, |E|+1}, so |T_i| = |E|+1 and |head_i| = |E|-1: hence
T_i = E u {x} for some x notin E and head_i = E \\ {y} for some y in E.  But
head_i = T_i \\ {i-1,i} = (E u {x}) \\ {i-1,i}, and removing two elements from a
set of size |E|+1 to land on E\\{y} forces {i-1,i} = {x,y}.  So EXACTLY ONE of
i-1, i lies in E -- for every i.  That is a proper 2-colouring of the cycle C_m
by (E, Z_m \\ E), which exists iff m is EVEN.  QED.

So the whole odd-hole family reduces to proving (STAR).  This script checks
whether (STAR) is forced, exhaustively, for even m.
"""
import sys
import time
from itertools import combinations

import pm_sat
from pm_enum import Config


def star_centre(m, arcs, holes_only=True):
    """Return every E for which the configuration satisfies (STAR).

    holes_only=True restricts the condition to the endpoint profiles of the
    HOLE arcs -- which is all the parity proof below actually uses, and which is
    the form that survives contact with the data (g-arcs with singleton blocks
    build chains that wander further from the centre)."""
    R = set()
    for (t, h, l) in arcs:
        if holes_only and l is None:
            continue
        R.add(t)
        R.add(h)
    out = []
    for E in range(1 << m):
        ok = True
        for P in R:
            d = bin(P ^ E).count('1')
            if d > 1:
                ok = False
                break
        if ok:
            out.append(E)
    return out


def proper_colour_class(m, E):
    """Is E a colour class of a proper 2-colouring of the cycle C_m, i.e. does
    every window {i-1,i} meet E in exactly one element?"""
    return all(bin(E & ((1 << ((i - 1) % m)) | (1 << i))).count('1') == 1
               for i in range(m))


def enumerate_feasible(m, per_partition=4000, time_budget=1200, gen='mod'):
    parts = pm_sat.dedup_partitions(m)
    found = []
    t0 = time.time()
    for pi, blocks in enumerate(parts):
        inst = pm_sat.PmInstance(m, blocks, gen_order=gen)
        from pysat.solvers import Glucose3
        S = Glucose3()
        for c in inst.clauses:
            S.add_clause(c)
        tvars = [inst.t(a, j) for a in range(inst.n) for j in range(m)]
        nm = 0
        while nm < per_partition and time.time() - t0 < time_budget:
            if not S.solve():
                break
            model = set(l for l in S.get_model() if l > 0)
            nm += 1
            tails = [sum(1 << j for j in range(m) if inst.t(a, j) in model)
                     for a in range(inst.n)]
            arcs = [(tails[a], tails[a] & ~inst.cvs[a], inst.labels[a])
                    for a in range(inst.n)]
            ok, info = Config(m, arcs).full_check()
            if ok:
                found.append((tuple(blocks), tuple(arcs)))
            S.add_clause([-v if v in model else v for v in tvars])
        S.delete()
        if pi % 20 == 0:
            print(f"  [{pi+1}/{len(parts)}] feasible so far={len(found)} "
                  f"t={time.time()-t0:.0f}s", flush=True)
        if time.time() - t0 > time_budget:
            print("  TIME BUDGET reached -- characterisation INCOMPLETE",
                  flush=True)
            return found, False
    return found, True


if __name__ == '__main__':
    m = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    budget = int(sys.argv[2]) if len(sys.argv) > 2 else 1800
    print(f"### exhaustive characterisation of P_{m}-feasible configurations")
    found, complete = enumerate_feasible(m, time_budget=budget)
    print(f"\nfeasible configurations found: {len(found)}  "
          f"(exhaustive: {complete})")
    for holes_only in (True, False):
        nostar = 0
        badcol = 0
        centres = {}
        for blocks, arcs in found:
            Es = star_centre(m, arcs, holes_only=holes_only)
            if not Es:
                nostar += 1
                if nostar <= 2:
                    print("  FAILS:", blocks, pm_sat.fmt_arcs(m, list(arcs)))
                continue
            for E in Es:
                centres[E] = centres.get(E, 0) + 1
                if not proper_colour_class(m, E):
                    badcol += 1
        tag = 'STAR-H (hole arcs only)' if holes_only else 'STAR (all arcs)'
        print(f"\n{tag}: holds for {len(found)-nostar}/{len(found)}; "
              f"fails for {nostar}")
        print(f"  centres that are NOT proper colour classes of C_{m}: {badcol}")
        print(f"  distinct centres: "
              f"{sorted((bin(E), c) for E, c in centres.items())[:12]}")
