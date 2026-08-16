"""Augmentation theorem test + focused high-rho / simple-DAG frontier checks."""
import sys, os, random, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen import (Digraph, random_dag, analyze, minimal_dicuts, rho, min_dicut,
                 pack3_all, beta)
from verifier import all_dicuts


def min_dicuts_size3(D):
    return [c for c in all_dicuts(D) if len(c) == 3]


def aug_hypothesis(D):
    """Augmentation Theorem hypothesis:
    large minimal dicuts (size>=4) pairwise arc-disjoint AND each has >=3 arcs
    lying in NO minimum(size-3) dicut. Returns True if hypothesis holds."""
    md = minimal_dicuts(D)
    large = [c for c in md if len(c) > 3]
    if not large:
        return False  # size-3-pure: not the interesting case
    s3 = min_dicuts_size3(D)
    core = set().union(*s3) if s3 else set()
    # pairwise arc-disjoint?
    for a, b in itertools.combinations(large, 2):
        if a & b:
            return False
    # each large dicut has >=3 free arcs (arc in no size-3 dicut)?
    for c in large:
        free = [a for a in c if a not in core]
        if len(free) < 3:
            return False
    return True


def test_augmentation(trials, seed=3):
    """Whenever hypothesis holds, verify 3 disjoint dijoins exist (soundness),
    and count how often it holds among mixed tau=3 instances (coverage)."""
    rng = random.Random(seed)
    holds = mixed = fails = 0
    for _ in range(trials):
        n = rng.randint(6, 11)
        p = rng.uniform(0.3, 0.7)
        D = random_dag(n, p, rng)
        info = analyze(D)
        if info is None or info['tau'] != 3 or info['pure']:
            continue
        mixed += 1
        if aug_hypothesis(D):
            holds += 1
            if not pack3_all(D):
                fails += 1
                print("AUG SOUNDNESS FAIL", n, D.arcs)
    print(f"[aug] mixed tau=3 instances={mixed}  hypothesis-holds={holds}  "
          f"soundness-fails={fails}")
    return fails == 0


def simple_dag_rho_scan(nmax=8, trials=200000, seed=5):
    """Do SIMPLE (no parallel) tau=3 DAGs reach rho>=4? Find min n and verify."""
    rng = random.Random(seed)
    best = {}
    fails = 0
    for _ in range(trials):
        n = rng.randint(5, nmax)
        p = rng.uniform(0.3, 0.85)
        # simple DAG: at most one arc per ordered pair (i<j)
        arcs = [(i, j) for i in range(n) for j in range(i + 1, n)
                if rng.random() < p]
        if not arcs:
            continue
        D = Digraph(n, arcs)
        info = analyze(D)
        if info is None or info['tau'] != 3:
            continue
        r = info['rho']
        if r not in best or n < best[r]:
            best[r] = n
        if r >= 4 and not pack3_all(D):
            fails += 1
            print("SIMPLE WOODALL FAIL", n, D.arcs)
    print(f"[simple] tau=3 SIMPLE DAGs: min n per rho = "
          f"{ {k: best[k] for k in sorted(best)} }  rho>=4 fails={fails}")
    return best, fails


def high_rho_search(trials, seed=7):
    """Bias toward high imbalance (parallel arcs) to stress the rho>=4 layer."""
    rng = random.Random(seed)
    tested = fails = 0
    rho_hist = {}
    worst = 0
    for _ in range(trials):
        n = rng.randint(7, 13)
        arcs = []
        for i in range(n):
            for j in range(i + 1, n):
                k = rng.choice([0, 0, 1, 1, 1, 2, 2, 3])  # bias to multi-arcs
                arcs += [(i, j)] * k
        if not arcs:
            continue
        D = Digraph(n, arcs)
        info = analyze(D)
        if info is None or info['tau'] != 3:
            continue
        r = info['rho']
        rho_hist[r] = rho_hist.get(r, 0) + 1
        worst = max(worst, r)
        if r >= 4:
            tested += 1
            if not pack3_all(D):
                fails += 1
                print("HIGHRHO WOODALL FAIL", n, r, D.arcs)
    print(f"[highrho] rho>=4 tested={tested}  fails={fails}  max_rho={worst}")
    print(f"[highrho] rho histogram={dict(sorted(rho_hist.items()))}")
    return fails == 0


if __name__ == "__main__":
    import time
    for fn, arg in [(test_augmentation, 8000), (high_rho_search, 30000)]:
        t = time.time(); fn(arg); print(f"  ({time.time()-t:.1f}s)")
    t = time.time(); simple_dag_rho_scan(); print(f"  ({time.time()-t:.1f}s)")
