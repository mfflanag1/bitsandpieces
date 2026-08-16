"""Validate the polychromatic reduction on MIXED-size instances, and probe the
open frontier (tau=3, rho>=4)."""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen import (Digraph, random_dag, analyze, poly3_colorable, pack3_all,
                 minimal_dicuts, rho, is_size3pure, min_dicut)


def validate_reduction(trials, seed=0):
    """Check poly3_colorable(minimal dicuts) == pack3_all(all dicuts) across
    random DAGs, focusing on MIXED-size tau=3 instances."""
    rng = random.Random(seed)
    checked = mixed = disagree = 0
    minsize_hist = {}
    for _ in range(trials):
        n = rng.randint(4, 9)
        p = rng.uniform(0.25, 0.7)
        D = random_dag(n, p, rng)
        info = analyze(D)
        if info is None or info['tau'] != 3:
            continue
        checked += 1
        md = minimal_dicuts(D)
        a = poly3_colorable(D, md)
        b = pack3_all(D)
        if a != b:
            disagree += 1
            print("DISAGREE", n, D.arcs, "poly=", a, "pack=", b)
        if not info['pure']:
            mixed += 1
            key = tuple(sorted(set(info['minsizes'])))
            minsize_hist[key] = minsize_hist.get(key, 0) + 1
    print(f"[reduction] tau=3 checked={checked} mixed-size={mixed} "
          f"disagreements={disagree}")
    print(f"[reduction] mixed minimal-dicut size-profiles seen: {minsize_hist}")
    return disagree == 0


def probe_frontier(trials, seed=1):
    """Search for tau=3 DAGs with large rho; record smallest n reaching each rho,
    verify 3 disjoint dijoins exist (Woodall) in every one."""
    rng = random.Random(seed)
    best_n_for_rho = {}         # rho -> (n, m, arcs)
    fails = 0
    maxrho = 0
    rho4_examples = []
    for _ in range(trials):
        n = rng.randint(6, 12)
        p = rng.uniform(0.3, 0.75)
        D = random_dag(n, p, rng)
        info = analyze(D)
        if info is None or info['tau'] != 3:
            continue
        r = info['rho']
        maxrho = max(maxrho, r)
        if r not in best_n_for_rho or n < best_n_for_rho[r][0]:
            best_n_for_rho[r] = (n, D.m, list(D.arcs))
        if r >= 4:
            ok = pack3_all(D)
            if not ok:
                fails += 1
                print("WOODALL FAIL", n, D.arcs)
            elif len(rho4_examples) < 3:
                rho4_examples.append((r, n, info['minsizes']))
    print(f"[frontier] max rho seen={maxrho}, rho>=4 fails={fails}")
    for r in sorted(best_n_for_rho):
        n, m, _ = best_n_for_rho[r]
        print(f"[frontier] rho={r}: smallest n={n} (m={m})")
    for r, n, sizes in rho4_examples:
        print(f"[frontier] rho={r} example n={n} minimal-dicut sizes={sizes} -> 3 dijoins OK")
    return fails == 0


if __name__ == "__main__":
    import time
    t0 = time.time()
    ok1 = validate_reduction(6000, seed=0)
    print(f"  ({time.time()-t0:.1f}s)")
    t0 = time.time()
    ok2 = probe_frontier(20000, seed=1)
    print(f"  ({time.time()-t0:.1f}s)")
    print("ALL OK" if (ok1 and ok2) else "PROBLEM")
