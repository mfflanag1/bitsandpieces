"""Extend the 'every realizable M1 is strongly base orderable' check to MORE
distinct M1 from the hard (small-core) region.  Runs is_sbo on each newly-seen
fingerprint; reports any non-SBO immediately (would be significant)."""
import sys, time, pickle
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[1]) + '/general')
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[1]) + '/general/rank4')
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[1]) + '/breakthrough')
import catalog as C
from matroid import Matroid, is_sbo
from m1build_fixed import build_M1
from verify_step0 import is_tau3, is_weakly_connected

def run(target_distinct=250, seed0=500000, s3_list=(0,1,2,3)):
    seen = {}
    non_sbo = []
    t0 = time.time()
    seed = seed0
    tested_sbo = 0
    while len(seen) < target_distinct:
        s3 = s3_list[seed % len(s3_list)]
        cs = ((4,5),(5,6),(4,5,6),(6,7))[seed % 4]
        g = C.gen_degree_seq(s3, seed, core_sizes=cs, overlap_bias=0.8)
        seed += 1
        if seed - seed0 > 40000:
            break
        if g is None: continue
        nsrc, arcs = g
        if not is_weakly_connected(nsrc, arcs): continue
        if not is_tau3(nsrc, arcs): continue
        M, active, dV = build_M1(nsrc, arcs)
        if M is None or M.r != 4 or len(M.ground) != 12: continue
        relabel = {e: i for i, e in enumerate(sorted(M.ground))}
        Mr = Matroid(range(12), [frozenset(relabel[x] for x in b) for b in M.bases])
        if len(Mr.bases) == 495: continue
        fp = C.fingerprint(Mr)
        if fp in seen: continue
        seen[fp] = 1
        sbo = is_sbo(Mr)
        tested_sbo += 1
        if not sbo:
            non_sbo.append((nsrc, arcs))
            print(f"  *** NON-SBO realizable M1! nbases={len(Mr.bases)} conn={C.is_connected(Mr)} mk4={C.has_MK4_minor(Mr)} arcs={arcs}", flush=True)
        if tested_sbo % 25 == 0:
            print(f"  distinct_sbo_tested={tested_sbo} non_sbo={len(non_sbo)} t={time.time()-t0:.0f}s", flush=True)
    print(f"\n[sbo_extend] distinct M1 SBO-tested: {tested_sbo}")
    print(f"[sbo_extend] NON-SBO found: {len(non_sbo)}")
    pickle.dump({'tested': tested_sbo, 'non_sbo': non_sbo}, open('/private/tmp/sbo_extend.pkl','wb'))

if __name__ == "__main__":
    run()
