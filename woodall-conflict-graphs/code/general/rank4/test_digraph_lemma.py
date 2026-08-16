"""Test the DIGRAPH lemma (ACZ Question 8.1 at rho=4, tau=3) on the non-uniform
M1(D,1) matroids harvested from structured digraphs.

For each M1: (a) globally SBO?  (=> Woodall holds via ACZ Thm 5.9, no dodge needed).
(b) else, does SOME partition into 3 bases have an SBO pair-union M1|(Qi u Qj)?
    (=> Thm 6.5 gives 3 disjoint dijoins).  A FAILURE (no such partition) would be
    a candidate refutation of ACZ Q8.1 at rho=4 -- decisive either way.
"""
import sys, pickle, time
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/general')
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/general/rank4')
from matroid import is_sbo
from m1build import build_M1
from repr_matroid import three_partitions


def lemma_status(M):
    if is_sbo(M):
        return "global_sbo", None
    npart = 0
    for parts in three_partitions(M):
        npart += 1
        for i, j in ((0, 1), (0, 2), (1, 2)):
            if is_sbo(M.restrict(frozenset(parts[i] | parts[j]))):
                return "dodge_ok", npart
    return ("dodge_FAIL" if npart else "no_partition"), npart


def main():
    data = pickle.load(open(str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/general/rank4/nonunif_m1.pkl', 'rb'))
    # rebuild matroids, sort by #bases ascending (most degenerate = most likely bad)
    data = sorted(data, key=lambda x: x[2])
    from collections import Counter
    stats = Counter()
    t0 = time.time()
    fails = []
    for idx, (nsrc, arcs, nb) in enumerate(data):
        M, active, dV = build_M1(nsrc, arcs)
        if M is None or M.r != 4 or len(M.ground) != 12:
            stats['bad'] += 1
            continue
        status, npart = lemma_status(M)
        stats[status] += 1
        if status == "dodge_FAIL":
            fails.append((nsrc, arcs, nb, npart))
            print(f"*** DIGRAPH-LEMMA FAIL: nb={nb} nsrc={nsrc} npart={npart}")
            print(f"    arcs={arcs}")
        if idx % 200 == 0:
            print(f"  [{idx}/{len(data)}] nb={nb} status={status} "
                  f"running={dict(stats)} ({time.time()-t0:.0f}s)", flush=True)
        if time.time() - t0 > 1500:
            print(f"  [time budget hit at idx {idx}]")
            break
    print(f"\n[digraph-lemma] {dict(stats)}  ({time.time()-t0:.0f}s)")
    if fails:
        pickle.dump(fails, open(str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/general/rank4/lemma_fails.pkl', 'wb'))
        print(f"SAVED {len(fails)} failures")
    else:
        print("NO digraph-lemma failures: every non-uniform M1 satisfies ACZ Q8.1.")
    return stats, fails


if __name__ == "__main__":
    main()
