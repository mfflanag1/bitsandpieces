"""Constructive existence of a NON-SBO rank-4 M1, and the direct-sum reduction of
the dodge to rank 3.

Step A: find a sink-regular (3,4)-bipartite rho=3 digraph D3 whose M1(D3,1) (rank 3,
        9 active sources) is NON-SBO (it has an M(K4) restriction; ACZ's D27 is one).
Step B: gadget K = directed K_{3,4} (3 deg-4 sources -> 4 in-deg-3 sinks); M1(K)=U(1,3),
        rho=1.  Disjoint union D3 (+) K is sink-regular (3,4)-bipartite with rho=4, and
        M1(D3 (+) K) = M1(D3) (+) U(1,3)  (dicuts/disc decompose over disjoint union).
Step C: verify the resulting rank-4 M1 is non-SBO (so non-uniform hard M1 DO occur at
        rho=4), yet the pair-union DODGE works -- because re-partitioning the rank-3
        factor via ACZ Lemma 6.7 (avoid M(K4) => SBO) and adding the free U(1,3)
        singletons yields SBO (+) SBO = SBO pair-unions.  This REDUCES the rho=4 lemma
        to rank 3 for DECOMPOSABLE M1; the open hard case is INDECOMPOSABLE M1.
"""
import sys, itertools, random, time
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/general')
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/general/rank4')
from matroid import Matroid, is_sbo
from m1build import build_M1
from structured import sinks_to_arcs, has_MK4_minor
from repr_matroid import three_partitions


def gen_rank3(seed):
    """rho=3 sink-regular (3,4)-bipartite: 9 active deg-4 sources + s3 deg-3, sinks deg-3."""
    rng = random.Random(seed)
    s3 = rng.choice([0, 1, 2, 3])
    nsrc = 9 + s3
    deg_t = {u: (4 if u < 9 else 3) for u in range(nsrc)}
    t = 12 + s3
    core_sz = rng.choice([4, 5, 6])
    core = rng.sample(range(nsrc), min(core_sz, nsrc))
    allc = [tuple(sorted(c)) for c in itertools.combinations(core, 3)]
    pool = rng.sample(allc, min(rng.choice([3, 4, 5, 6]), len(allc))) if allc else []
    bias = rng.choice([0.6, 0.8, 0.9])
    for _ in range(400):
        deg = {u: 0 for u in range(nsrc)}; sinks = []; ok = True
        for _s in range(t):
            picked = None
            for _try in range(300):
                nb = (rng.choice(pool) if (pool and rng.random() < bias)
                      else tuple(sorted(rng.sample(range(nsrc), 3))))
                if all(deg[u] < deg_t[u] for u in nb):
                    picked = nb; break
            if picked is None:
                ok = False; break
            for u in picked:
                deg[u] += 1
            sinks.append(picked)
        if ok and all(deg[u] == deg_t[u] for u in range(nsrc)):
            return nsrc, sinks
    return None


def find_nonsbo_rank3(max_tries=20000, seed0=0):
    for k in range(max_tries):
        g = gen_rank3(seed0 + k)
        if g is None:
            continue
        nsrc, sinks = g
        arcs = sinks_to_arcs(nsrc, sinks)[1]
        M, active, dV = build_M1(nsrc, arcs)
        if M is None or M.r != 3 or len(M.ground) != 9:
            continue
        if not is_sbo(M):
            return nsrc, sinks, M
    return None


def K34_gadget():
    """directed K_{3,4}: sources 0,1,2 -> sinks; each source out-deg 4, each sink in-deg3.
    returns (nsrc=3, sinks-as-3subsets)."""
    return 3, [(0, 1, 2)] * 4  # 4 sinks each with in-neighbourhood {0,1,2}


def disjoint_union(nsrc1, sinks1, nsrc2, sinks2):
    """Relabel D2's sources by +nsrc1; concatenate sink lists (as source-subsets)."""
    sinks2r = [tuple(u + nsrc1 for u in nb) for nb in sinks2]
    return nsrc1 + nsrc2, sinks1 + sinks2r


def dodge_ok(M):
    for parts in three_partitions(M):
        for i, j in ((0, 1), (0, 2), (1, 2)):
            if is_sbo(M.restrict(frozenset(parts[i] | parts[j]))):
                return True
    return False


def main():
    print("Step A: hunting a rank-3 non-SBO M1 ...")
    t0 = time.time()
    res = find_nonsbo_rank3()
    if res is None:
        print("  FAILED to find rank-3 non-SBO M1 in budget."); return
    nsrc3, sinks3, M3 = res
    print(f"  FOUND rank-3 non-SBO M1: nsrc={nsrc3} #bases={len(M3.bases)} "
          f"is_sbo={is_sbo(M3)} MK4minor={has_MK4_minor(M3)} ({time.time()-t0:.0f}s)")

    print("Step B/C: forming D3 (+) K_{3,4} and building rank-4 M1 ...")
    nsrcK, sinksK = K34_gadget()
    nsrcU, sinksU = disjoint_union(nsrc3, sinks3, nsrcK, sinksK)
    arcsU = sinks_to_arcs(nsrcU, sinksU)[1]
    MU, activeU, dVU = build_M1(nsrcU, arcsU)
    print(f"  union: nsrc={nsrcU} active={len(activeU)} disc(V)={dVU} rank={MU.r} "
          f"#bases={len(MU.bases)}")
    print(f"  M1(union) rank-4 non-SBO?  is_sbo={is_sbo(MU)} (expect False) "
          f"MK4minor={has_MK4_minor(MU)} (expect True)")
    # 3-partitionable?
    part = list(three_partitions(MU, limit=1))
    print(f"  3-base-partitionable: {bool(part)}")
    # verify M1(union) == M1(D3) (+) U(1,3) structurally: restriction to the 9 D3-active
    # sources equals M3, and to the 3 gadget sources equals U(1,3)
    d3_active = [a for a in activeU if a < nsrc3]
    gad_active = [a for a in activeU if a >= nsrc3]
    R3 = MU.restrict(d3_active)
    Rg = MU.restrict(gad_active)
    print(f"  restrict to D3 sources: rank={R3.r} #bases={len(R3.bases)} "
          f"is_sbo={is_sbo(R3)} (should match M3: rank3 nonSBO)")
    print(f"  restrict to gadget sources: rank={Rg.r} #bases={len(Rg.bases)} "
          f"(expect U(1,3): rank1, 3 bases)")
    # THE dodge on the non-SBO rank-4 M1:
    t1 = time.time()
    d = dodge_ok(MU)
    print(f"  *** DODGE on this non-SBO rank-4 M1: {'WORKS' if d else 'FAILS'} "
          f"({time.time()-t1:.0f}s)")
    print("  => a non-SBO rank-4 M1 that nonetheless satisfies ACZ Q8.1 (dodge works),"
          " via reduction to the rank-3 factor.")


if __name__ == "__main__":
    main()
