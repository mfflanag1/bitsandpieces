"""Aggressive hunt for a NON-SBO M1(D,1) at rank 4 (rho=4, tau=3).
We KNOW non-SBO M1 exist at rank 3 (ACZ's D27 gives M1 ~= M(K4)); the question is
whether they occur at rank 4, and if so whether the pair-union dodge (ACZ Q8.1) works.

Strategy: vary structure widely -- number of distinct sink-neighbourhoods, size of the
"core" they concentrate on, s3 inactive sources -- to push M1 off uniform toward the
non-transversal M(K4)-like obstruction.  Test is_sbo(M1) directly; on any non-SBO M1,
immediately test the dodge.
"""
import sys, itertools, random, time, pickle
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/general')
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/general/rank4')
from matroid import is_sbo
from m1build import build_M1
from structured import sinks_to_arcs
from repr_matroid import three_partitions


def gen(seed):
    rng = random.Random(seed)
    s3 = rng.choice([0, 1, 2, 3, 4, 5, 6])
    nsrc = 12 + s3
    deg_t = {u: (4 if u < 12 else 3) for u in range(nsrc)}
    t = 16 + s3
    core_sz = rng.choice([4, 5, 6, 7, 8, 9])
    core = rng.sample(range(nsrc), min(core_sz, nsrc))
    # pool of distinct favoured neighbourhoods; small pool => heavy reuse
    pool_sz = rng.choice([3, 4, 5, 6, 8, 12, 20])
    allc = [tuple(sorted(c)) for c in itertools.combinations(core, 3)]
    if len(allc) < 1:
        return None
    pool = rng.sample(allc, min(pool_sz, len(allc)))
    bias = rng.choice([0.5, 0.7, 0.85, 0.95])
    for _ in range(500):
        deg = {u: 0 for u in range(nsrc)}
        sinks = []
        ok = True
        for _s in range(t):
            picked = None
            for _try in range(300):
                if pool and rng.random() < bias:
                    nb = rng.choice(pool)
                else:
                    nb = tuple(sorted(rng.sample(range(nsrc), 3)))
                if all(deg[u] < deg_t[u] for u in nb):
                    picked = nb
                    break
            if picked is None:
                ok = False
                break
            for u in picked:
                deg[u] += 1
            sinks.append(picked)
        if ok and all(deg[u] == deg_t[u] for u in range(nsrc)):
            return sinks_to_arcs(nsrc, sinks)
    return None


def dodge_ok(M):
    for parts in three_partitions(M):
        for i, j in ((0, 1), (0, 2), (1, 2)):
            if is_sbo(M.restrict(frozenset(parts[i] | parts[j]))):
                return True
    return False


def main(trials, seed0, budget=1500):
    from collections import Counter
    t0 = time.time()
    stats = Counter()
    nonsbo = []
    for k in range(trials):
        if time.time() - t0 > budget:
            print(f"[budget hit at {k}]"); break
        g = gen(seed0 + k)
        if g is None:
            stats['genfail'] += 1; continue
        nsrc, arcs = g
        M, active, dV = build_M1(nsrc, arcs)
        if M is None or M.r != 4 or len(M.ground) != 12:
            stats['bad'] += 1; continue
        stats['tested'] += 1
        if len(M.bases) == 495:
            stats['uniform'] += 1; continue
        stats['nonuniform'] += 1
        if is_sbo(M):
            stats['sbo'] += 1
        else:
            stats['NONSBO'] += 1
            d = dodge_ok(M)
            print(f"*** NON-SBO M1 found seed={seed0+k} nb={len(M.bases)} nsrc={nsrc} "
                  f"dodge_ok={d}", flush=True)
            nonsbo.append((nsrc, arcs, len(M.bases), d))
            if not d:
                print(f"    !!! DODGE FAILS -- candidate refutation of ACZ Q8.1: arcs={arcs}")
        if k % 500 == 0:
            print(f"  [{k}] {dict(stats)} ({time.time()-t0:.0f}s)", flush=True)
    print(f"[hunt] {dict(stats)} ({time.time()-t0:.0f}s)")
    if nonsbo:
        pickle.dump(nonsbo, open(str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/general/rank4/nonsbo_m1.pkl', 'wb'))
        print(f"SAVED {len(nonsbo)} non-SBO M1 instances; dodge fails = {sum(1 for x in nonsbo if not x[3])}")
    else:
        print("NO non-SBO M1 found.")


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("trials", type=int, nargs="?", default=20000)
    ap.add_argument("--seed", type=int, default=500000)
    ap.add_argument("--budget", type=int, default=1500)
    args = ap.parse_args()
    main(args.trials, args.seed, args.budget)
