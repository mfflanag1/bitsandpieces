"""Structured (3,4)-bipartite sink-regular rho=4 digraph search, to find the
NON-UNIFORM / non-SBO M1(D,1) matroids that random instances miss.

Model: a sink-regular (3,4)-bipartite rho=4 digraph <=> a 3-uniform multi-hypergraph
H on the sources, where each SINK is a 3-subset (its in-neighbourhood), 12 sources
have degree 4 (ACTIVE) and s3 sources have degree 3 (inactive), #sinks t = 16+s3,
disc(V)=4.  M1(D,1) lives on the 12 active sources.

We generate H with DESIGNED OVERLAP (few distinct sink-neighbourhoods, concentrated
on subsets of the active sources) to force dependencies in M1, then test the
DIGRAPH LEMMA (ACZ Question 8.1 at rho=4, tau=3): can the 3 bases be chosen so a
pair-union M1|(Qi u Qj) is SBO?
"""
import sys, os, itertools, random
# locate the project root by marker subdirs (robust to renaming the tree),
# stopping at the filesystem root so a missing marker cannot loop forever.
_WROOT = os.path.dirname(os.path.abspath(__file__))
while _WROOT != os.path.dirname(_WROOT) and not (
        os.path.isdir(os.path.join(_WROOT, 'general')) and
        os.path.isdir(os.path.join(_WROOT, 'breakthrough'))):
    _WROOT = os.path.dirname(_WROOT)
sys.path.insert(0, os.path.join(_WROOT, 'general'))
sys.path.insert(0, os.path.join(_WROOT, 'general', 'rank4'))
from matroid import Matroid, is_sbo, M_K4
from m1build import build_M1
from repr_matroid import three_partitions, lemma_holds


def sinks_to_arcs(nsrc, sinks):
    """sinks: list of 3-tuples/sets of source indices. Returns (nsrc, arcs)."""
    arcs = []
    sink_id = nsrc
    for nb in sinks:
        for u in nb:
            arcs.append((u, sink_id))
        sink_id += 1
    return nsrc, arcs


def gen_structured(s3, seed, overlap_bias=0.6):
    """Generate a sink-hypergraph with degree seq (12 active deg-4, s3 deg-3),
    biased to REUSE 3-subsets (overlap) to force M1 dependencies."""
    rng = random.Random(seed)
    nsrc = 12 + s3
    active = list(range(12))
    deg_target = {u: (4 if u < 12 else 3) for u in range(nsrc)}
    t = 16 + s3
    # a pool of "favoured" 3-subsets concentrated on a random subset of active sources
    core = rng.sample(active, rng.choice([5, 6, 7]))
    fav = [tuple(sorted(c)) for c in itertools.combinations(core, 3)]
    for _ in range(400):
        deg = {u: 0 for u in range(nsrc)}
        sinks = []
        ok = True
        for _s in range(t):
            # try to pick a 3-subset respecting remaining capacity
            picked = None
            for _try in range(200):
                if fav and rng.random() < overlap_bias:
                    nb = rng.choice(fav)
                else:
                    nb = tuple(sorted(rng.sample(range(nsrc), 3)))
                if all(deg[u] < deg_target[u] for u in nb):
                    picked = nb
                    break
            if picked is None:
                ok = False
                break
            for u in picked:
                deg[u] += 1
            sinks.append(picked)
        if ok and all(deg[u] == deg_target[u] for u in range(nsrc)):
            return sinks_to_arcs(nsrc, sinks)
    return None


_MK4 = M_K4()


def contract(M, e):
    """M/e for a non-loop e: ground - e, bases = {B-e : e in B basis}."""
    con_bases = set(frozenset(b - {e}) for b in M.bases if e in b)
    rem = [x for x in M.ground if x != e]
    return Matroid(rem, con_bases)


def has_MK4_minor(M):
    """Complete test: does M (rank<=4) have an M(K4) minor (rank 3, 6 elements)?
    An M(K4)-minor of a rank-4 matroid arises by contracting an independent set C
    and deleting D with the result rank 3 on 6 elements.  Since M(K4) has rank 3:
      - C=empty: a 6-element RESTRICTION of rank 3;
      - |C|=1  : contract one non-loop, then a 6-element restriction of rank 3;
      - |C|=2  : contract two (rank drops to <=2) -> too low, impossible for rank4.
    For rank-3 M, only C=empty applies.  We handle general rank up to 4."""
    ground = list(M.ground)
    # C = empty : restrictions
    if _scan_rank3_six(M):
        return True
    if M.r >= 4:
        for e in ground:
            if not any(e in b for b in M.bases):
                continue  # loop, skip
            Mc = contract(M, e)
            if Mc.r >= 3 and _scan_rank3_six(Mc):
                return True
    return False


def _scan_rank3_six(M):
    """Any 6-element restriction of M isomorphic to M(K4)?"""
    for six in itertools.combinations(M.ground, 6):
        R = M.restrict(six)
        if R.r == 3 and iso_to_MK4(R):
            return True
    return False


def iso_to_MK4(R):
    """Rigorous isomorphism test R ~= M(K4) (6 elements, rank 3, 16 bases)."""
    if len(R.ground) != 6 or R.r != 3 or len(R.bases) != 16:
        return False
    rel = list(R.ground)
    target = _MK4.bases
    for perm in itertools.permutations(range(6)):
        mp = {rel[i]: perm[i] for i in range(6)}
        mapped = frozenset(frozenset(mp[x] for x in b) for b in R.bases)
        if mapped == target:
            return True
    return False


def circuit_sig(M):
    """Signature: sorted sizes of circuits (minimal dependent sets)."""
    ground = list(M.ground)
    indep = M.indep()
    circuits = []
    for k in range(1, len(ground) + 1):
        for C in itertools.combinations(ground, k):
            Cs = frozenset(C)
            if Cs in indep:
                continue
            if all(frozenset(C[:i] + C[i + 1:]) in indep for i in range(len(C))):
                circuits.append(k)
    return tuple(sorted(circuits))


def run(count, seed0=0):
    from collections import Counter
    stats = Counter()
    sig_types = Counter()
    fails = []
    for k in range(count):
        s3 = random.Random(seed0 + k).choice([0, 1, 2, 3])
        g = gen_structured(s3, seed0 + k)
        if g is None:
            stats['gen_fail'] += 1
            continue
        nsrc, arcs = g
        M, active, dV = build_M1(nsrc, arcs)
        if M is None:
            stats['no_bases'] += 1
            continue
        if M.r != 4 or len(M.ground) != 12:
            stats['bad_shape'] += 1
            continue
        stats['tested'] += 1
        nb = len(M.bases)
        uniform = (nb == 495)
        if uniform:
            stats['uniform'] += 1
        else:
            stats['nonuniform'] += 1
            sig_types[nb] += 1
            # digraph lemma test
            if is_sbo(M):
                stats['nonunif_global_sbo'] += 1
            else:
                stats['nonunif_not_sbo'] += 1
                hold, npart = lemma_holds(M, {})
                if hold:
                    stats['lemma_ok'] += 1
                else:
                    stats['lemma_FAIL'] += 1
                    fails.append((nsrc, arcs, nb))
                    print(f"  *** DIGRAPH LEMMA FAIL seed={seed0+k} nbases={nb} nsrc={nsrc}")
                    print(f"      arcs={arcs}")
    print(f"[structured] {dict(stats)}")
    print(f"[structured] non-uniform M1 by #bases: {dict(sig_types)}")
    return stats, fails


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("count", type=int, nargs="?", default=200)
    ap.add_argument("--seed", type=int, default=0)
    args = ap.parse_args()
    run(args.count, seed0=args.seed)
