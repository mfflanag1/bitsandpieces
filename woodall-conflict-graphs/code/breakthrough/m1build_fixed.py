"""CORRECTED build_M1(D,1)  (ACZ arXiv:2202.00392, Def 4.7).

BUG in general/rank4/m1build.py (found Step-0 audit, cross-checked vs brute all-dicut
reference and by hand):  for a source-subset S, it only used the maximal down-set
T=covered(S) and DROPPED the constraint entirely when that cut delta^+ was empty
(all arcs from S land in fully-covered sinks).  But then the genuine binding dicut is
T = covered(S) minus one covered sink: still a dicut (delta^+ = that sink's in-arcs),
with disc = cov-1-|S|, giving constraint  |Q cap S| >= cov - |S|.  Skipping it
UNDER-constrains M1 and reports spurious bases.  This bites exactly the dense/closed
source-subsets (cov > |S|) that the structured-overlap catalog is built to probe.

Fix: per S, req = 1 + max{ disc(U) : U=S u T a valid dicut } :
   has_out (some arc S->uncovered sink)  => req = 1 + cov - |S|
   else, cov>=1 (drop one covered sink)   => req = cov - |S|
   else (S has no out-arcs)               => no dicut, skip.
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
    """Return (Matroid M1(D,1), active list, disc_V).  M is None if no bases."""
    outdeg = {}
    Nin = {}
    for (u, v) in arcs:
        outdeg[u] = outdeg.get(u, 0) + 1
        Nin.setdefault(v, set()).add(u)
    sources = list(range(nsrc))
    sinks = sorted(Nin.keys())
    active = [u for u in sources if outdeg.get(u, 0) == 4]
    disc_V = len(sinks) - len(sources)

    constraints = []  # (frozenset(S cap active), req)
    for r in range(1, nsrc + 1):
        for S in itertools.combinations(sources, r):
            Sset = set(S)
            cov = 0
            has_out = False
            for t in sinks:
                nb = Nin[t]
                if nb <= Sset:
                    cov += 1
                elif nb & Sset:
                    has_out = True
            if has_out:
                req = 1 + cov - len(S)
            elif cov >= 1:
                req = cov - len(S)          # drop-one-covered-sink dicut
            else:
                continue                     # S has no outgoing arcs: no dicut
            if req < 1:
                continue
            Sa = frozenset(Sset & set(active))
            constraints.append((Sa, req))

    best = {}
    for Sa, req in constraints:
        if Sa not in best or req > best[Sa]:
            best[Sa] = req
    constraints = [(Sa, req) for Sa, req in best.items() if req >= 1]

    def is_basis(Q):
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
