"""Canonical ACZ-reduced hard class for unit tau=3, rho=4:
sink-regular (3,4)-bipartite digraphs.  Vertices 0..nsrc-1 are SOURCES, the rest
SINKS.  Dicuts are determined by the SOURCE subset (a sink t is in the down-set
iff all its in-neighbours are), so we enumerate 2^#sources, not 2^n.

rho(3,D)=4 <=> exactly 12 sources of out-degree 4 (rest out-degree 3),
sinks in-degree 3.  Degree balance: t = s3 + 16 sinks, s3 deg-3 sources.
"""
import sys, random, itertools
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[1]) + '/general')
from gen import Digraph


def bip_dicuts(nsrc, arcs):
    """Minimal dicuts (frozenset of arc indices) via source-subset enumeration."""
    Vt = sorted({v for (u, v) in arcs})
    # in-neighbours (sources) of each sink
    Nin = {t: set() for t in Vt}
    for i, (u, v) in enumerate(arcs):
        Nin[v].add(u)
    src = list(range(nsrc))
    cuts = set()
    for r in range(1, nsrc + 1):
        for S in itertools.combinations(src, r):
            Sset = set(S)
            # down-set U = S + sinks whose in-neighbourhood subset S
            Usinks = {t for t in Vt if Nin[t] <= Sset}
            # dicut arcs: (s in S) -> (t not in U)
            cut = frozenset(i for i, (u, v) in enumerate(arcs)
                            if u in Sset and v not in Usinks)
            if cut:
                cuts.add(cut)
    cuts = sorted(cuts, key=len)
    minimal = []
    for c in cuts:
        if not any(m <= c for m in minimal):
            minimal.append(c)
    return minimal


def pack3_bip(nsrc, arcs, mindicuts):
    from pysat.solvers import Glucose3
    from pysat.formula import IDPool
    m = len(arcs)
    pool = IDPool(); var = lambda a, c: pool.id((a, c))
    s = Glucose3()
    for a in range(m):
        s.add_clause([var(a, 0), var(a, 1), var(a, 2)])
        for c1, c2 in itertools.combinations(range(3), 2):
            s.add_clause([-var(a, c1), -var(a, c2)])
    for C in mindicuts:
        for c in range(3):
            s.add_clause([var(a, c) for a in C])
    ok = s.solve(); s.delete()
    return bool(ok)


def gen_bipartite(s3, seed, simple=True, tries=300):
    rng = random.Random(seed)
    nsrc = s3 + 12
    t = s3 + 16
    src_deg = [3] * s3 + [4] * 12
    sinks = list(range(nsrc, nsrc + t))
    for _ in range(tries):
        src_stubs = []
        for u in range(nsrc):
            src_stubs += [u] * src_deg[u]
        sink_stubs = []
        for v in sinks:
            sink_stubs += [v] * 3
        rng.shuffle(sink_stubs)
        arcs, ok, pairs = [], True, set()
        for i, u in enumerate(src_stubs):
            v = sink_stubs[i]
            if simple and (u, v) in pairs:
                ok = False; break
            pairs.add((u, v)); arcs.append((u, v))
        if ok:
            return nsrc, arcs
    return None


def stress(count, seed0=0, s3_choices=(0, 1, 2), verbose=False):
    fails = tested = tau_bad = 0
    tausizes = {}
    for k in range(count):
        s3 = random.Random(seed0 + k).choice(s3_choices)
        g = gen_bipartite(s3, seed0 + k)
        if g is None:
            continue
        nsrc, arcs = g
        md = bip_dicuts(nsrc, arcs)
        tau = min(len(c) for c in md)
        tausizes[tau] = tausizes.get(tau, 0) + 1
        if tau != 3:
            tau_bad += 1
            continue
        # rho=4 guaranteed by construction (12 deg-4 sources); confirm large dicuts exist
        nlarge = sum(1 for c in md if len(c) > 3)
        tested += 1
        if not pack3_bip(nsrc, arcs, md):
            fails += 1
            print("BIPARTITE rho=4 WOODALL FAIL:", nsrc, arcs)
        if verbose and tested <= 3:
            print(f"  ok: nsrc={nsrc} sinks={s3+16} #mindicuts={len(md)} "
                  f"#large={nlarge} maxsize={max(len(c) for c in md)}")
    print(f"[bipartite] tau distribution={tausizes}  tau!=3 rejects={tau_bad}")
    print(f"[bipartite] rho=4 (3,4)-bipartite tested={tested}  Woodall fails={fails}")
    return fails == 0


if __name__ == "__main__":
    import time
    t0 = time.time()
    ok = stress(1500, verbose=True)
    print(f"ALL OK={ok}  ({time.time()-t0:.1f}s)")
