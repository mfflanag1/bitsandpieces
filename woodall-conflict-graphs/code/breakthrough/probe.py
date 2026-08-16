"""Counterexample probe over the HARD region (small overlap cores => very
non-uniform M1).  For EVERY valid, weakly-connected, tau=3, rank-4-on-12 instance
we test BOTH decisive properties inline:
    - does M1 have an M(K4) minor?   (would break the separating-invariant claim)
    - does M1 FAIL the dodge?         (would be the MAJOR counterexample)
Reports any violation immediately, tracks distinct fingerprints, and prints the
tau-distribution actually emitted.
"""
import sys, itertools, random, time, pickle
from collections import Counter
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[1]) + '/general')
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[1]) + '/general/rank4')
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[1]) + '/breakthrough')
import catalog as C
from matroid import Matroid
from m1build_fixed import build_M1
from verify_step0 import compute_tau, is_tau3, is_weakly_connected
from repr_matroid import lemma_holds


def probe(n_iter=6000, seed0=100000, s3_list=(0, 1, 2, 3),
          core_sizes=(4, 5, 6), overlap_bias=0.75):
    stats = Counter()
    fps = set()
    dodge_fail = []
    mk4_present = []
    tau_dist = Counter()
    t0 = time.time()
    seed = seed0
    for it in range(n_iter):
        if it % 500 == 0:
            print(f"  [probe] it={it} tested={stats['tested']} distinct={len(fps)} "
                  f"dodgefail={len(dodge_fail)} mk4={len(mk4_present)} t={time.time()-t0:.0f}s",
                  flush=True)
        s3 = s3_list[it % len(s3_list)]
        g = C.gen_degree_seq(s3, seed, core_sizes=core_sizes, overlap_bias=overlap_bias)
        seed += 1
        if g is None:
            stats['genfail'] += 1
            continue
        nsrc, arcs = g
        if it % 7 == 0:
            tau_dist[compute_tau(nsrc, arcs)] += 1
        if not is_weakly_connected(nsrc, arcs):
            stats['disconnected'] += 1
            continue
        if not is_tau3(nsrc, arcs):
            stats['tau_ne_3'] += 1
            continue
        M, active, dV = build_M1(nsrc, arcs)
        if M is None or M.r != 4 or len(M.ground) != 12:
            stats['bad_shape'] += 1
            continue
        stats['tested'] += 1
        relabel = {e: i for i, e in enumerate(sorted(M.ground))}
        Mr = Matroid(range(12), [frozenset(relabel[x] for x in b) for b in M.bases])
        # decisive tests on EVERY instance
        if C.has_MK4_minor(Mr):
            mk4_present.append((nsrc, arcs))
            print(f"  *** M(K4) MINOR PRESENT in a realizable M1! nbases={len(Mr.bases)} arcs={arcs}", flush=True)
        hold, npart = lemma_holds(Mr, {})
        if not hold:
            dodge_fail.append((nsrc, arcs))
            print(f"  *** DODGE FAILURE (MAJOR)! nbases={len(Mr.bases)} connected={C.is_connected(Mr)} arcs={arcs}", flush=True)
        if len(Mr.bases) != 495:
            fps.add(C.fingerprint(Mr))
    print(f"\n[probe] done {time.time()-t0:.0f}s  tested={stats['tested']} "
          f"distinct_nonuniform_fp={len(fps)}")
    print(f"[probe] stats={dict(stats)}")
    print(f"[probe] tau_dist(sampled)={dict(tau_dist)}")
    print(f"[probe] DODGE FAILURES: {len(dodge_fail)}")
    print(f"[probe] M(K4)-minor present: {len(mk4_present)}")
    pickle.dump({'fps': fps, 'dodge_fail': dodge_fail, 'mk4': mk4_present,
                 'stats': dict(stats), 'tau_dist': dict(tau_dist)},
                open('/private/tmp/probe.pkl', 'wb'))
    return dodge_fail, mk4_present, fps


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('--n', type=int, default=6000)
    ap.add_argument('--seed', type=int, default=100000)
    args = ap.parse_args()
    probe(args.n, seed0=args.seed)
