"""Empirical rank-4 lemma test over the canonical hard class (sink-regular (3,4)-
bipartite, rho=4).  For each instance:
  - build M1(D,1);  check it is rank-4 on 12 elements, 3-base-partitionable
  - test GLOBAL SBO of M1 (if SBO => Woodall holds trivially via ACZ Thm 5.9)
  - if not globally SBO: over ALL partitions into 3 disjoint bases, test whether
    SOME partition has an SBO pair-union M1|(Qi u Qj)  (the rank-4 Lemma 6.7 dodge).
    Record the fraction of partitions that dodge; a dodge FAILURE (no partition
    works) would refute the lemma.
"""
import sys, random, time
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/general')
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/general/rank4')
from bipartite import gen_bipartite
from matroid import Matroid, is_sbo
from m1build import build_M1, three_disjoint_bases, all_three_partitions


def partition_dodges(M, parts):
    """For a partition [B1,B2,B3], does some pair-union restriction come out SBO?"""
    pairs = [(0, 1), (0, 2), (1, 2)]
    for i, j in pairs:
        sub = parts[i] | parts[j]
        if is_sbo(M.restrict(sub)):
            return True
    return False


def analyze(nsrc, arcs):
    M, active, disc_V = build_M1(nsrc, arcs)
    if M is None:
        return {"ok": False, "reason": "no bases"}
    info = {"ok": True, "n": len(M.ground), "rank": M.r, "nbases": len(M.bases)}
    # global SBO?
    info["global_sbo"] = is_sbo(M)
    # 3-base partition exists?
    p0 = three_disjoint_bases(M)
    info["has_3part"] = p0 is not None
    if info["global_sbo"]:
        info["dodge"] = True  # trivially, every restriction SBO
        info["npart"] = None
        info["ndodge"] = None
        return info
    # not globally SBO: examine all 3-partitions
    parts = list(all_three_partitions(M))
    info["npart"] = len(parts)
    ndodge = sum(1 for p in parts if partition_dodges(M, p))
    info["ndodge"] = ndodge
    info["dodge"] = (ndodge > 0) if parts else None
    return info


def run(count, seed0=1000, s3_choices=(0, 1, 2)):
    t0 = time.time()
    stats = {"tested": 0, "tau_bad": 0, "no_bases": 0, "global_sbo": 0,
             "not_sbo": 0, "dodge_ok": 0, "dodge_fail": 0, "no_3part": 0}
    ranks = {}
    nbfail = 0
    fail_instances = []
    for k in range(count):
        s3 = random.Random(seed0 + k).choice(s3_choices)
        g = gen_bipartite(s3, seed0 + k)
        if g is None:
            continue
        nsrc, arcs = g
        # verify tau=3 via a quick min-dicut check is expensive; rely on construction.
        info = analyze(nsrc, arcs)
        if not info["ok"]:
            stats["no_bases"] += 1
            continue
        stats["tested"] += 1
        ranks[info["rank"]] = ranks.get(info["rank"], 0) + 1
        if info["rank"] != 4 or info["n"] != 12:
            nbfail += 1
        if not info["has_3part"]:
            stats["no_3part"] += 1
        if info["global_sbo"]:
            stats["global_sbo"] += 1
        else:
            stats["not_sbo"] += 1
            if info["dodge"]:
                stats["dodge_ok"] += 1
            else:
                stats["dodge_fail"] += 1
                fail_instances.append((nsrc, arcs, info))
                print("DODGE FAILURE:", nsrc, info)
    dt = time.time() - t0
    print(f"\n[rank4 empirical] tested={stats['tested']} no_bases={stats['no_bases']} "
          f"({dt:.1f}s)")
    print(f"  M1 rank distribution: {ranks}  (bad rank/size instances={nbfail})")
    print(f"  3-base-partitionable: {stats['tested']-stats['no_3part']}/{stats['tested']}"
          f"  (no_3part={stats['no_3part']})")
    print(f"  GLOBAL SBO M1:        {stats['global_sbo']}/{stats['tested']}")
    print(f"  NOT globally SBO:     {stats['not_sbo']}/{stats['tested']}")
    print(f"    of those, pair-union dodge SUCCEEDS: {stats['dodge_ok']}")
    print(f"    of those, pair-union dodge FAILS:    {stats['dodge_fail']}")
    return stats, fail_instances


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("count", type=int, nargs="?", default=50)
    ap.add_argument("--seed", type=int, default=1000)
    args = ap.parse_args()
    run(args.count, seed0=args.seed)
