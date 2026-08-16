"""Matroid utilities + SBO test, and M1(D,1) construction from a sink-regular
(3,4)-bipartite rho=4 digraph (ACZ arXiv:2202.00392, Def 4.7).

A matroid is stored as: ground = tuple of elements; bases = frozenset of
frozensets (all same size r = rank). Independent sets = all subsets of bases.
"""
import itertools
from functools import lru_cache


class Matroid:
    __slots__ = ("ground", "bases", "r", "_indep")

    def __init__(self, ground, bases):
        self.ground = tuple(ground)
        self.bases = frozenset(frozenset(b) for b in bases)
        assert self.bases, "no bases"
        self.r = len(next(iter(self.bases)))
        assert all(len(b) == self.r for b in self.bases), "bases not equicardinal"
        self._indep = None

    def indep(self):
        """Set of all independent sets (as frozensets), = all subsets of bases."""
        if self._indep is None:
            I = set()
            for b in self.bases:
                bl = tuple(b)
                for k in range(len(bl) + 1):
                    for c in itertools.combinations(bl, k):
                        I.add(frozenset(c))
            self._indep = I
        return self._indep

    def is_basis(self, S):
        return frozenset(S) in self.bases

    def restrict(self, sub):
        """Restriction M|sub. Bases of M|sub = maximal independent subsets of sub."""
        sub = frozenset(sub)
        I = self.indep()
        # rank of sub
        rr = max((len(x) for x in I if x <= sub), default=0)
        rb = [x for x in I if x <= sub and len(x) == rr]
        return Matroid(sorted(sub), rb)

    def rank(self, S):
        S = frozenset(S)
        I = self.indep()
        return max((len(x) for x in I if x <= S), default=0)


def is_sbo(M):
    """Strongly base orderable test.

    Def: for every pair of bases B1,B2 there is a bijection sigma:B1->B2 with
    (B1 - X) u sigma(X) a basis for all X subset B1.  Standard reduction: sigma
    fixes B1 cap B2; enumerate bijections on the symmetric difference only.
    """
    bases = list(M.bases)
    for B1 in bases:
        for B2 in bases:
            if B1 is B2:
                continue
            common = B1 & B2
            d1 = sorted(B1 - B2)
            d2 = sorted(B2 - B1)
            # need a bijection sigma: d1 -> d2 s.t. for all X subset d1,
            # (B1 - X) u sigma(X) in bases.  (common part fixed.)
            found = False
            for perm in itertools.permutations(d2):
                sigma = dict(zip(d1, perm))
                ok = True
                for k in range(len(d1) + 1):
                    if not ok:
                        break
                    for X in itertools.combinations(d1, k):
                        newB = (B1 - set(X)) | {sigma[x] for x in X}
                        if frozenset(newB) not in M.bases:
                            ok = False
                            break
                if ok:
                    found = True
                    break
            if not found:
                return False
    return True


def is_sbo_fullbij(M):
    """Same as is_sbo but enumerates FULL bijections B1->B2 (no fixing common).
    Slower; used only to validate is_sbo on small matroids."""
    bases = list(M.bases)
    Bset = M.bases
    for B1 in bases:
        b1 = sorted(B1)
        for B2 in bases:
            if B1 is B2:
                continue
            b2 = sorted(B2)
            found = False
            for perm in itertools.permutations(b2):
                sigma = dict(zip(b1, perm))
                ok = True
                for k in range(len(b1) + 1):
                    if not ok:
                        break
                    for X in itertools.combinations(b1, k):
                        newB = (B1 - set(X)) | {sigma[x] for x in X}
                        if frozenset(newB) not in Bset:
                            ok = False
                            break
                if ok:
                    found = True
                    break
            if not found:
                return False
    return True


# ---- known matroids for validation ----

def M_K4():
    """Cycle matroid of K4: 6 edges, rank 3. Edges = pairs of {0,1,2,3}.
    Bases = spanning trees = 3-edge acyclic subsets."""
    verts = [0, 1, 2, 3]
    edges = list(itertools.combinations(verts, 2))  # 6 edges labelled 0..5
    idx = {e: i for i, e in enumerate(edges)}

    def acyclic(subset):
        parent = {v: v for v in verts}

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x
        for i in subset:
            a, b = edges[i]
            ra, rb = find(a), find(b)
            if ra == rb:
                return False
            parent[ra] = rb
        return True

    bases = [frozenset(c) for c in itertools.combinations(range(6), 3) if acyclic(c)]
    return Matroid(range(6), bases)


def uniform(n, r):
    return Matroid(range(n), [frozenset(c) for c in itertools.combinations(range(n), r)])


def transversal(ground, sets):
    """Transversal matroid: independent = partial transversal of `sets`.
    Bases = maximum partial transversals. Compute via matching."""
    ground = list(ground)
    # independent set: subset X that can be matched into distinct sets (Hall)
    def matchable(X):
        X = list(X)
        # bipartite matching X -> set-indices
        adj = {x: [i for i, s in enumerate(sets) if x in s] for x in X}
        matchS = {}

        def aug(x, seen):
            for i in adj[x]:
                if i not in seen:
                    seen.add(i)
                    if i not in matchS or aug(matchS[i], seen):
                        matchS[i] = x
                        return True
            return False
        cnt = 0
        for x in X:
            if aug(x, set()):
                cnt += 1
        return cnt == len(X)

    r = 0
    for k in range(len(ground) + 1):
        if any(matchable(c) for c in itertools.combinations(ground, k)):
            r = k
    bases = [frozenset(c) for c in itertools.combinations(ground, r) if matchable(c)]
    return Matroid(ground, bases)


if __name__ == "__main__":
    print("Validation of SBO tester:")
    mk4 = M_K4()
    print(f"  M(K4): rank={mk4.r} #bases={len(mk4.bases)} "
          f"SBO={is_sbo(mk4)} (expect False)  fullbij={is_sbo_fullbij(mk4)}")
    u24 = uniform(4, 2)
    print(f"  U(2,4): SBO={is_sbo(u24)} (expect True)  fullbij={is_sbo_fullbij(u24)}")
    u48 = uniform(8, 4)
    print(f"  U(4,8): SBO={is_sbo(u48)} (expect True)")
    # a transversal matroid (transversal => SBO)
    t = transversal(range(6), [ {0,1,2},{2,3,4},{4,5,0} ])
    print(f"  transversal: rank={t.r} SBO={is_sbo(t)} (expect True)")
    # M(K4) is graphic; a graphic non-K4, e.g. M(K4 minus edge) should be SBO
    # (it's a series-parallel graphic matroid => SBO)
