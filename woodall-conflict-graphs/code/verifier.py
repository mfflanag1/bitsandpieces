"""
Exact verifier for Woodall's conjecture (dijoin packing).

Woodall (1976): in every digraph, min dicut size (tau) == max number of
pairwise-disjoint dijoins (nu).  Open; smallest general open case tau=3.

Definitions (Feofiloff survey conventions):
  - Arc (u,v): u = positive end (tail), v = negative end (head).
  - A SOURCE is S subset V with no arc entering S, i.e. for every arc (u,v),
    not (v in S and u not in S).  Equivalently S is closed under in-neighbours.
    Nontrivial source: S != {} and S != V.
  - A DICUT (cut) is the nonempty set of arcs LEAVING a nontrivial source S:
    delta^+(S) = {(u,v): u in S, v not in S}, when delta^-(S) = {}.
  - A DIJOIN is a set of arcs meeting every dicut; equivalently contracting it
    makes the digraph strongly connected.

Capacities: each arc has a capacity u_a in {0,1,2,...}.  u_a = 0 => "null" arc
(present for cut structure but usable by NO dijoin).  Dicut capacity = sum of
capacities of its arcs.  A packing of size k: dijoins J_1..J_k (as arc sets of
capacity-positive arcs) with each arc a in at most u_a of them.  Unit Woodall =
all capacities 1.

This module gives:
  min_dicut(D)          -> (tau, witness_source)
  all_dicuts(D)         -> list of dicuts (as frozenset of arc indices)
  pack_exists(D, k)     -> bool, via SAT (python-sat)
  pack_exists_ilp(D, k) -> bool, independent check via PuLP ILP
  pack_bruteforce(D, k) -> bool, exhaustive (tiny instances only)
"""

from itertools import product, combinations
from functools import lru_cache


class Digraph:
    """Directed multigraph with per-arc capacities.

    arcs: list of (u, v) with u != v.  cap: list of ints (default all 1).
    Vertices are 0..n-1.
    """

    def __init__(self, n, arcs, cap=None):
        self.n = n
        self.arcs = list(arcs)
        self.m = len(self.arcs)
        if cap is None:
            cap = [1] * self.m
        assert len(cap) == self.m
        self.cap = list(cap)

    def copy(self):
        return Digraph(self.n, list(self.arcs), list(self.cap))


# ----------------------------------------------------------------------------
# Sources and dicuts
# ----------------------------------------------------------------------------

def _in_neighbors(D):
    inn = [set() for _ in range(D.n)]
    for (u, v) in D.arcs:
        inn[v].add(u)
    return inn


def sources(D):
    """Yield every nontrivial source S (as a frozenset of vertices).

    S is a source iff closed under in-neighbours.  Enumerate all subsets for
    small n; O(2^n * m).  Fine for n <= ~18.
    """
    inn = _in_neighbors(D)
    n = D.n
    for mask in range(1, (1 << n) - 1):  # skip empty and full
        S = mask
        ok = True
        for v in range(n):
            if (S >> v) & 1:
                # all in-neighbours of v must be in S
                for u in inn[v]:
                    if not ((S >> u) & 1):
                        ok = False
                        break
                if not ok:
                    break
        if ok:
            yield frozenset(v for v in range(n) if (S >> v) & 1)


def dicut_arcs(D, S):
    """Arc indices leaving source S (its dicut)."""
    Sset = S
    return [i for i, (u, v) in enumerate(D.arcs) if u in Sset and v not in Sset]


def all_dicuts(D):
    """All dicuts as list of frozenset(arc indices).  Nonempty only.

    A dicut with capacity 0 (all its arcs null) is still a real dicut that a
    dijoin cannot meet -> such a digraph has NO dijoin.
    """
    out = []
    seen = set()
    for S in sources(D):
        cut = frozenset(dicut_arcs(D, S))
        if cut and cut not in seen:
            seen.add(cut)
            out.append(cut)
    return out


def min_dicut(D):
    """(tau, witness S).  tau = min capacity of a dicut.

    If some nontrivial source has empty delta^+ (disconnected), returns tau=0.
    """
    best = None
    best_S = None
    saw_source = False
    for S in sources(D):
        saw_source = True
        cut = dicut_arcs(D, S)
        w = sum(D.cap[i] for i in cut)
        # empty delta^+ => tau 0 (no dijoin possible)
        if not cut:
            return 0, S
        if best is None or w < best:
            best = w
            best_S = S
    if not saw_source:
        # strongly connected already -> no nontrivial source -> no dicut;
        # empty dijoin works, tau = +inf conceptually; return large.
        return float('inf'), None
    return best, best_S


# ----------------------------------------------------------------------------
# Packing: does there exist a packing of k disjoint dijoins?
# ----------------------------------------------------------------------------

def pack_exists(D, k, dicuts=None):
    """SAT: exist k dijoins J_0..J_{k-1}, each arc a in <= cap(a) of them,
    each J_c meeting every dicut.  Null arcs (cap 0) in no dijoin.
    Returns bool.  Uses python-sat.
    """
    from pysat.solvers import Glucose3
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool

    if dicuts is None:
        dicuts = all_dicuts(D)

    # If any dicut has total capacity 0, no dijoin exists at all.
    for C in dicuts:
        if sum(D.cap[i] for i in C) == 0:
            return False if k >= 1 else True
    if k == 0:
        return True

    pool = IDPool()
    def var(a, c):
        return pool.id(('x', a, c))

    solver = Glucose3()

    # arc a used in <= cap(a) colors
    for a in range(D.m):
        lits = [var(a, c) for c in range(k)]
        cp = D.cap[a]
        if cp == 0:
            for L in lits:
                solver.add_clause([-L])
        elif cp < k:
            cnf = CardEnc.atmost(lits=lits, bound=cp, vpool=pool,
                                 encoding=EncType.seqcounter)
            for cl in cnf.clauses:
                solver.add_clause(cl)
        # cp >= k: no constraint needed

    # each color c meets each dicut C: OR_{a in C, cap(a)>0} x[a,c]
    for C in dicuts:
        pos = [i for i in C if D.cap[i] > 0]
        for c in range(k):
            solver.add_clause([var(a, c) for a in pos])

    sat = solver.solve()
    solver.delete()
    return bool(sat)


def extract_packing(D, k, dicuts=None):
    """Return list of k arc-index sets forming a valid packing, or None."""
    from pysat.solvers import Glucose3
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool

    if dicuts is None:
        dicuts = all_dicuts(D)
    for C in dicuts:
        if sum(D.cap[i] for i in C) == 0:
            return None
    if k == 0:
        return []
    pool = IDPool()
    def var(a, c):
        return pool.id(('x', a, c))
    solver = Glucose3()
    for a in range(D.m):
        lits = [var(a, c) for c in range(k)]
        cp = D.cap[a]
        if cp == 0:
            for L in lits:
                solver.add_clause([-L])
        elif cp < k:
            cnf = CardEnc.atmost(lits=lits, bound=cp, vpool=pool,
                                 encoding=EncType.seqcounter)
            for cl in cnf.clauses:
                solver.add_clause(cl)
    for C in dicuts:
        pos = [i for i in C if D.cap[i] > 0]
        for c in range(k):
            solver.add_clause([var(a, c) for a in pos])
    if not solver.solve():
        solver.delete()
        return None
    model = set(l for l in solver.get_model() if l > 0)
    solver.delete()
    Js = [set() for _ in range(k)]
    for a in range(D.m):
        for c in range(k):
            if var(a, c) in model:
                Js[c].add(a)
    return Js


# ----------------------------------------------------------------------------
# Independent verification methods
# ----------------------------------------------------------------------------

def pack_exists_ilp(D, k, dicuts=None):
    """Independent ILP feasibility check via PuLP (CBC)."""
    import pulp
    if dicuts is None:
        dicuts = all_dicuts(D)
    for C in dicuts:
        if sum(D.cap[i] for i in C) == 0:
            return False
    if k == 0:
        return True
    prob = pulp.LpProblem("pack", pulp.LpMinimize)
    y = {(a, c): pulp.LpVariable(f"y_{a}_{c}", cat="Binary")
         for a in range(D.m) for c in range(k)}
    prob += 0
    for a in range(D.m):
        prob += pulp.lpSum(y[a, c] for c in range(k)) <= D.cap[a]
    for C in dicuts:
        pos = [i for i in C if D.cap[i] > 0]
        for c in range(k):
            prob += pulp.lpSum(y[a, c] for a in pos) >= 1
    status = prob.solve(pulp.PULP_CBC_CMD(msg=0))
    return pulp.LpStatus[status] == "Optimal"


def is_dijoin(D, J):
    """Check arc-set J (indices) meets every dicut and uses no null arc."""
    if any(D.cap[i] == 0 for i in J):
        return False
    for C in all_dicuts(D):
        if not (set(J) & C):
            return False
    return True


def pack_bruteforce(D, k, dicuts=None):
    """Exhaustive over colorings {0..k-1, unused}^m.  Only for tiny m."""
    if dicuts is None:
        dicuts = all_dicuts(D)
    for C in dicuts:
        if sum(D.cap[i] for i in C) == 0:
            return False
    if k == 0:
        return True
    m = D.m
    # colors: 0..k-1 = used in that dijoin (unit cap assumed here), k = unused
    # For unit capacities each arc in at most one dijoin -> single color.
    assert all(c == 1 for c in D.cap), "bruteforce assumes unit capacities"
    for coloring in product(range(k + 1), repeat=m):
        ok = True
        for C in dicuts:
            for c in range(k):
                if not any(coloring[a] == c for a in C):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return True
    return False


def nu(D, dicuts=None):
    """Max packing size (for unit or capacitated).  tau is an upper bound."""
    if dicuts is None:
        dicuts = all_dicuts(D)
    if not dicuts:
        return float('inf')  # already strongly connected
    tau, _ = min_dicut(D)
    if tau == float('inf'):
        return float('inf')
    k = int(tau)
    while k > 0:
        if pack_exists(D, k, dicuts):
            return k
        k -= 1
    return 0


# ----------------------------------------------------------------------------
if __name__ == "__main__":
    import sys
    sys.exit("Import this module; run selftest.py for tests.")
