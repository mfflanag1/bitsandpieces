"""Step 0 verification.

(a) Independent reference for the M1(D,1) basis predicate that enumerates ALL
    dicuts U of the digraph directly (U subset of V=sources+sinks with no arc
    ENTERING U, and at least one arc LEAVING U), imposing |Q cap U| >= 1+disc(U),
    disc(U)=#sinks(U)-#sources(U).  Compared against m1build.build_M1's
    constraint-derived predicate on small random bipartite digraphs.

(b) Correct min-dicut tau.  A bipartite source->sink dicut is U = S u T with
    S subset sources and T subset {sinks fully covered by S}.  |delta^+(U)| =
    sum over sinks t NOT in T of |Nin(t) cap S|.  Minimising over T (keeping the
    cut nonempty): drop every covered sink; if the remaining (uncovered) arc-sum
    is >=1 that is the value, else we must leave one covered sink in, costing its
    in-degree (=3 here).  So every (3,4) instance has a size-3 dicut (V minus a
    sink); tau EXACTLY 3 iff no source-subset yields an uncovered arc-sum of 1 or 2.
"""
import sys, os, itertools, random
_HERE = os.path.dirname(os.path.abspath(__file__))                        # woodall/breakthrough
_GEN = os.path.join(_HERE, os.pardir, 'general')
sys.path.insert(0, _GEN)
sys.path.insert(0, os.path.join(_GEN, 'rank4'))
sys.path.insert(0, _HERE)
# corrected builder: general/rank4/m1build under-constrains M1 (drops the
# drop-one-covered-sink dicut), giving spurious bases and 2 mismatches against the
# independent all-dicut reference below; m1build_fixed gives 0.
from m1build_fixed import build_M1


def digraph_parts(nsrc, arcs):
    outdeg = {}
    Nin = {}
    for (u, v) in arcs:
        outdeg[u] = outdeg.get(u, 0) + 1
        Nin.setdefault(v, set()).add(u)
    sources = list(range(nsrc))
    sinks = sorted(Nin.keys())
    return sources, sinks, Nin, outdeg


def all_dicuts(sources, sinks, Nin):
    """Yield (Sset, Tset) for every dicut U=S u T (delta^-(U)=empty, delta^+(U) nonempty)
    by brute force over ALL source-subsets and ALL subsets of the covered sinks."""
    for r in range(len(sources) + 1):
        for S in itertools.combinations(sources, r):
            Sset = set(S)
            covered = [t for t in sinks if Nin[t] <= Sset]
            # delta^+(U) = arcs from S to sinks not in T ; enumerate all T subset covered
            for tr in range(len(covered) + 1):
                for T in itertools.combinations(covered, tr):
                    Tset = set(T)
                    # cut size = arcs from S to sinks not in T
                    cut = sum(len(Nin[t] & Sset) for t in sinks if t not in Tset)
                    if cut == 0:
                        continue  # not a genuine dicut (delta^+ empty)
                    yield Sset, Tset, cut


def ref_bases_brute(nsrc, arcs, active, R):
    """Independent basis family: Q (R-subset of active) is a basis iff for every
    dicut U, |Q cap U| >= 1 + disc(U).  Q are sources so Q cap U = Q cap S."""
    sources, sinks, Nin, _ = digraph_parts(nsrc, arcs)
    dicuts = []
    for Sset, Tset, cut in all_dicuts(sources, sinks, Nin):
        disc = len(Tset) - len(Sset)
        dicuts.append((frozenset(Sset), disc))
    bases = []
    for Q in itertools.combinations(active, R):
        Qs = set(Q)
        ok = True
        for Sset, disc in dicuts:
            if len(Qs & Sset) < 1 + disc:
                ok = False
                break
        if ok:
            bases.append(frozenset(Q))
    return set(bases)


def compute_tau(nsrc, arcs):
    """Correct minimum dicut size, over ALL nontrivial down-sets INCLUDING empty ones.

    For a source subset S the minimal leaving-cut is val(S) = sum over sinks t with
    Nin(t) NOT subset of S of |Nin(t) & S| (take T = all covered sinks).  Ranging over
    nonempty PROPER S covers every nontrivial down-set's minimal cut.  val(S)==0 is a
    nontrivial down-set with an EMPTY dicut => the digraph is disconnected => tau=0
    (weakly connected <=> tau>0).  The earlier version skipped val==0 and so reported
    a positive tau for disconnected instances; this one returns 0 for them.
    """
    sources, sinks, Nin, _ = digraph_parts(nsrc, arcs)
    if not sinks:
        return None
    best = min(len(Nin[t]) for t in sinks)   # V minus a min-indegree sink is a genuine dicut
    found_zero = False
    for r in range(1, len(sources)):          # nonempty PROPER source subsets
        for S in itertools.combinations(sources, r):
            Sset = set(S)
            val = 0
            for t in sinks:
                nb = Nin[t]
                if not (nb <= Sset):
                    val += len(nb & Sset)
            if val == 0:
                found_zero = True             # nontrivial down-set with empty dicut
            elif val < best:
                best = val
    return 0 if found_zero else best


def is_tau3(nsrc, arcs):
    """Fast filter: tau EXACTLY 3  <=>  no nonempty PROPER source-subset yields a
    leaving arc-sum of 0, 1 or 2 (min dicut is always <=3 via V-minus-a-sink).  An
    arc-sum of 0 is a nontrivial down-set with an empty dicut => disconnected => tau=0,
    so it is rejected too (the earlier version only rejected sums of 1 or 2 and so
    passed disconnected instances).  Uses bitmasks + early exit.  Assumes all sink
    in-degrees are 3 (sink-regular)."""
    Nin = {}
    for (u, v) in arcs:
        Nin.setdefault(v, 0)
        Nin[v] |= (1 << u)
    masks = list(Nin.values())
    full = (1 << nsrc) - 1
    for S in range(1, full):        # nonempty PROPER source subsets (exclude S = all sources)
        val = 0
        for m in masks:
            if m & S == m:          # sink fully covered by S -> droppable, contributes 0
                continue
            val += bin(m & S).count('1')
            if val >= 3:
                break
        if val <= 2:
            return False            # dicut of size 0 (disconnected), 1 or 2 -> tau < 3
    return True


def is_weakly_connected(nsrc, arcs):
    """Undirected connectivity of the bipartite (sources+sinks) graph.  A
    disconnected instance splits into components with an empty dicut between them
    (a size-0 dicut => tau=0), so it is NOT a genuine tau=3 ACZ instance and must
    be excluded.  is_tau3 alone does not catch this (it treats a zero uncovered
    arc-sum as the always-available size-3 sink cut)."""
    verts = set(range(nsrc))
    for (u, v) in arcs:
        verts.add(v)
    parent = {x: x for x in verts}
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    for (u, v) in arcs:
        parent[find(u)] = find(v)
    roots = {find(x) for x in verts}
    return len(roots) == 1


def small_random_bipartite(seed):
    """Small source->sink bipartite digraph with disc(V)=4 and >=4 deg-4 sources.
    Kept small (<=~7 sources, ~11 sinks => |V|<=18) so brute all-U is feasible."""
    rng = random.Random(seed)
    nsrc = rng.choice([6, 7])
    nsink = nsrc + 4  # disc(V)=4 so build_M1 uses R=4
    # aim: 4-6 sources at degree exactly 4.  Assign sink in-neighbourhoods (indeg 3)
    # then check; retry a few times to land >=4 deg-4 sources.
    for _try in range(60):
        arcs = []
        deg = {u: 0 for u in range(nsrc)}
        sid = nsrc
        for _ in range(nsink):
            k = rng.choice([2, 3])
            nb = rng.sample(range(nsrc), k)
            for u in nb:
                arcs.append((u, sid)); deg[u] += 1
            sid += 1
        if sum(1 for u in range(nsrc) if deg[u] == 4) >= 4:
            return nsrc, arcs
    return nsrc, arcs


def verify_a(trials=300):
    agree = mismatch = skipped = 0
    for s in range(trials):
        nsrc, arcs = small_random_bipartite(s)
        M, active, dV = build_M1(nsrc, arcs)
        if dV != 4 or len(active) < 4:
            skipped += 1
            continue
        m1bases = set(M.bases) if M is not None else set()
        refb = ref_bases_brute(nsrc, arcs, active, dV)
        if m1bases == refb:
            agree += 1
        else:
            mismatch += 1
            if mismatch <= 5:
                print(f"  MISMATCH seed={s} nsrc={nsrc}")
                print(f"    m1build#={len(m1bases)} ref#={len(refb)}")
                print(f"    only in m1build: {sorted(m1bases-refb)[:3]}")
                print(f"    only in ref:     {sorted(refb-m1bases)[:3]}")
                print(f"    arcs={arcs}")
    print(f"[verify_a] agree={agree} mismatch={mismatch} skipped={skipped}")
    return mismatch == 0


def hand_example():
    """Tiny hand-checked dicut example.
    Sources {0,1,2,3}, sinks: t4={0,1,2}, t5={0,1,3}, t6={0,2,3}, t7={1,2,3}.
    disc(V)=4-4=0 ... instead use a clean disc example below in comment.
    We hand-verify tau and one basis constraint on a designed instance.
    """
    # 4 sources, 8 sinks each a 3-subset chosen so all sources deg (some 4).
    # Build a concrete instance where we can hand-check the min dicut.
    # sources 0,1,2 ; sinks a={0,1}, b={0,2}, c={1,2}. 3 sources, 3 sinks.
    nsrc = 3
    arcs = [(0, 3), (1, 3), (0, 4), (2, 4), (1, 5), (2, 5)]
    sources, sinks, Nin, _ = digraph_parts(nsrc, arcs)
    # By hand: min dicut. Sink indeg all 2 -> V-minus-a-sink = 2.
    # S={0}: covered? sink needs both nbrs in S. none covered. uncovered arc-sum
    #   = arcs from {0} = to sink3 (1) + sink4 (1) = 2.
    # S={0,1}: covered sink3 ({0,1}). uncovered: sink4 has 0 in S ->1; sink5 has 1->1; sum=2.
    # So tau=2 for this instance.
    tau = compute_tau(nsrc, arcs)
    print(f"[hand] indeg-2 triangle instance: tau={tau} (hand-computed 2) -> {'OK' if tau==2 else 'FAIL'}")

    # A CONNECTED instance with a genuine size-1 dicut: sink3 has indeg 1 (from
    # source 0), and 0 is tied into the rest via 0->4 so the digraph is connected.
    nsrc2 = 3
    arcs2 = [(0, 3), (0, 4), (1, 4), (2, 4), (1, 5), (2, 5)]  # sink3 indeg1; connected
    tau2 = compute_tau(nsrc2, arcs2)
    print(f"[hand] size-1-dicut instance: tau={tau2} (hand-computed 1) -> {'OK' if tau2==1 else 'FAIL'}")

    # A DISCONNECTED instance: {0,3} is a separate component, so {0,3} is a nontrivial
    # down-set with an empty dicut -> tau=0.  The earlier compute_tau wrongly reported 1.
    nsrc3 = 3
    arcs3 = [(0, 3), (1, 4), (2, 4), (1, 5), (2, 5)]  # component {0,3} split off
    tau3 = compute_tau(nsrc3, arcs3)
    print(f"[hand] disconnected instance: tau={tau3} (hand-computed 0) -> {'OK' if tau3==0 else 'FAIL'}")
    print(f"[hand] disconnected is_weakly_connected -> "
          f"{'OK' if not is_weakly_connected(nsrc3, arcs3) else 'FAIL'}")


if __name__ == "__main__":
    hand_example()
    ok = verify_a(400)
    print("STEP0(a) build_M1 matches independent all-dicut reference:", ok)
