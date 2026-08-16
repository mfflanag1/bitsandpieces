"""
General (mixed-size) tau=3 Woodall tooling.

Frontier (this session): size-3-pure tau=3 is fully solved (GHS 2022; ACZ 2023
rho=0).  ACZ P1-P4 settle unit-weight tau=3 for rho in {0,1,2,3}.  Hence the
open region is EXACTLY: unit weights, tau=3, rho >= 4 (necessarily
non-size-3-pure, since size-3-pure => every beta_v = 0 mod 3 => rho=0).

This module adds, on top of verifier.py:
  beta(D), rho(D, tau)             -- ACZ imbalance parameter
  minimal_dicuts(D)                -- inclusion-minimal dicuts
  is_size3pure(D)
  poly3_colorable(D)               -- polychromatic 3-coloring of the MINIMAL
                                      dicut hypergraph (every minimal dicut sees
                                      all 3 colors).  == 3 disjoint dijoins.
  pack3_all(D)                     -- 3 disjoint dijoins via ALL dicuts (verifier)
Cross-check poly3_colorable == pack3_all validates the polychromatic reduction
for MIXED cut sizes (campaign validated only the size-3 conflict-graph form).
"""
import sys, os, itertools, random
# locate the project root by marker subdirs (robust to renaming the tree),
# stopping at the filesystem root so a missing marker cannot loop forever.
_WROOT = os.path.dirname(os.path.abspath(__file__))
while _WROOT != os.path.dirname(_WROOT) and not (
        os.path.isdir(os.path.join(_WROOT, 'general')) and
        os.path.isdir(os.path.join(_WROOT, 'breakthrough'))):
    _WROOT = os.path.dirname(_WROOT)
sys.path.insert(0, _WROOT)
from verifier import Digraph, sources, dicut_arcs, all_dicuts, min_dicut, pack_exists


def beta(D):
    b = [0] * D.n
    for (u, v) in D.arcs:
        b[u] += 1
        b[v] -= 1
    return b


def rho(D, tau=3):
    b = beta(D)
    return sum(x % tau for x in b) // tau


def minimal_dicuts(D):
    """Inclusion-minimal dicuts (as frozensets of arc indices)."""
    cuts = all_dicuts(D)
    cuts_sorted = sorted(cuts, key=len)
    minimal = []
    for c in cuts_sorted:
        if not any(m <= c for m in minimal):
            minimal.append(c)
    return minimal


def is_size3pure(D, tau=3):
    return all(len(c) == tau for c in minimal_dicuts(D))


def poly3_colorable(D, mindicuts=None):
    """SAT: 3-color the arcs (each arc exactly one color) so every MINIMAL
    dicut contains all 3 colors.  Returns bool.
    (Equivalent to 3 disjoint dijoins restricted to hitting minimal dicuts.)"""
    from pysat.solvers import Glucose3
    from pysat.formula import IDPool
    if mindicuts is None:
        mindicuts = minimal_dicuts(D)
    pool = IDPool()
    var = lambda a, c: pool.id(('x', a, c))
    s = Glucose3()
    for a in range(D.m):
        s.add_clause([var(a, 0), var(a, 1), var(a, 2)])          # >=1 color
        for c1, c2 in itertools.combinations(range(3), 2):        # <=1 color
            s.add_clause([-var(a, c1), -var(a, c2)])
    for C in mindicuts:
        for c in range(3):
            s.add_clause([var(a, c) for a in C])                  # color c hits C
    ok = s.solve()
    s.delete()
    return bool(ok)


def pack3_all(D):
    return pack_exists(D, 3)


# --------------------------------------------------------------------------
# random DAG generator with control over imbalance
# --------------------------------------------------------------------------
def random_dag(n, p, rng):
    order = list(range(n))
    arcs = []
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < p:
                arcs.append((order[i], order[j]))
                if rng.random() < p * 0.5:     # allow parallel to raise imbalance
                    arcs.append((order[i], order[j]))
    return Digraph(n, arcs)


def analyze(D):
    tau, _ = min_dicut(D)
    if tau == 0 or tau == float('inf'):
        return None
    md = minimal_dicuts(D)
    sizes = sorted(len(c) for c in md)
    return dict(tau=tau, rho=rho(D, 3), n=D.n, m=D.m,
                minsizes=sizes, pure=all(s == 3 for s in sizes),
                nlarge=sum(1 for s in sizes if s > 3))
