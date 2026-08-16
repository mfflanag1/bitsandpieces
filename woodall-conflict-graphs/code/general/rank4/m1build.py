"""Build M1(D,1) (ACZ Def 4.7) from a sink-regular (3,4)-bipartite rho=4 digraph.

Ground set of M1 = active vertices a(V) = the 12 excess sources (out-degree tau+1=4).
disc(U) = (#sinks in U) - (#sources in U).
Q (subset of active sources, |Q| = disc(V) = rho = 4) is a BASIS of M1 iff for every
dicut delta^+(U) of D:  |Q cap U| >= 1 + disc(U).

For a bipartite digraph, a dicut is given by a source subset S with U = S u {sinks t
whose in-neighbourhood is contained in S} (the maximal down-set on S, which maximises
disc(U) hence gives the binding constraint for that S).  Q cap U = Q cap S (Q is sources).
So the constraint from S is: |Q cap S| >= 1 + cov(S) - |S|, where cov(S) = #sinks fully
covered by S.  We require it for every S making delta^+(U) nonempty & U != V.
"""
import sys, os, itertools
# locate the project root by marker subdirs (robust to renaming the tree),
# stopping at the filesystem root so a missing marker cannot loop forever.
_WROOT = os.path.dirname(os.path.abspath(__file__))
while _WROOT != os.path.dirname(_WROOT) and not (
        os.path.isdir(os.path.join(_WROOT, 'general')) and
        os.path.isdir(os.path.join(_WROOT, 'breakthrough'))):
    _WROOT = os.path.dirname(_WROOT)
sys.path.insert(0, os.path.join(_WROOT, 'general'))
sys.path.insert(0, os.path.join(_WROOT, 'general', 'rank4'))
from matroid import Matroid


def build_M1(nsrc, arcs):
    """Return Matroid M1(D,1) on the active (deg-4) sources, plus the active list."""
    # source out-degrees
    outdeg = {}
    Nin = {}
    for (u, v) in arcs:
        outdeg[u] = outdeg.get(u, 0) + 1
        Nin.setdefault(v, set()).add(u)
    sources = list(range(nsrc))
    sinks = sorted(Nin.keys())
    active = [u for u in sources if outdeg.get(u, 0) == 4]  # excess sources
    disc_V = len(sinks) - len(sources)
    # gather binding constraints: for each source subset S, req = 1 + cov(S) - |S|
    # We only need constraints with req >= 1 and that correspond to a genuine dicut.
    # Enumerate all S subset sources.  cov(S) = #sinks with Nin[t] <= S.
    constraints = []  # list of (frozenset(S cap active), req)
    src_set = set(sources)
    for r in range(1, nsrc + 1):
        for S in itertools.combinations(sources, r):
            Sset = set(S)
            covered = [t for t in sinks if Nin[t] <= Sset]
            cov = len(covered)
            # U = S u covered ; dicut needs delta^+(U) nonempty and U != V.
            # delta^+(U): arcs from S to sinks not in covered.  nonempty iff some
            # arc (u in S) -> (t not covered).  U=V impossible (has sources+sinks).
            # disc(U) = cov - |S|
            req = 1 + cov - len(S)
            if req < 1:
                continue
            # verify delta^+(U) nonempty: exists arc u in S, v not in covered
            covset = set(covered)
            has_out = any((u in Sset and v not in covset) for (u, v) in arcs)
            if not has_out:
                continue
            Sa = frozenset(Sset & set(active))
            constraints.append((Sa, req))
    # dedup / keep strongest: for identical Sa keep max req
    best = {}
    for Sa, req in constraints:
        if Sa not in best or req > best[Sa]:
            best[Sa] = req
    constraints = [(Sa, req) for Sa, req in best.items() if req >= 1]

    def is_basis(Q):
        if len(Q) != disc_V:
            return False
        for Sa, req in constraints:
            if len(Q & Sa) < req:
                return False
        return True

    bases = []
    for Q in itertools.combinations(active, disc_V):
        Qs = frozenset(Q)
        if is_basis(Qs):
            bases.append(Qs)
    if not bases:
        return None, active, disc_V
    return Matroid(active, bases), active, disc_V


def three_disjoint_bases(M):
    """Find a partition of M's ground set into 3 disjoint bases (Thm 4.8 guarantees
    it exists when |ground| = 3*rank). Return list [B1,B2,B3] or None."""
    ground = set(M.ground)
    r = M.r
    if len(ground) != 3 * r:
        return None
    bases = list(M.bases)
    # backtracking: pick B1, then B2 disjoint, then check remainder is a basis
    byel = {}
    for b in bases:
        for e in b:
            byel.setdefault(e, []).append(b)
    for B1 in bases:
        rem1 = ground - B1
        for B2 in bases:
            if B2 & B1:
                continue
            B3 = frozenset(rem1 - B2)
            if len(B3) == r and B3 in M.bases:
                return [B1, B2, B3]
    return None


def all_three_partitions(M, limit=None):
    """Yield all partitions into 3 disjoint bases (unordered up to the fixed B3=rest)."""
    ground = set(M.ground)
    r = M.r
    if len(ground) != 3 * r:
        return
    bases = list(M.bases)
    seen = set()
    cnt = 0
    for B1 in bases:
        rem1 = ground - B1
        for B2 in bases:
            if B2 & B1:
                continue
            B3 = frozenset(rem1 - B2)
            if len(B3) == r and B3 in M.bases:
                key = frozenset([B1, B2, B3])
                if key in seen:
                    continue
                seen.add(key)
                yield [B1, B2, B3]
                cnt += 1
                if limit and cnt >= limit:
                    return
