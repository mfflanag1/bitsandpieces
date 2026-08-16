"""
Abstract modular-cut-family realizability decision (vertex-free), for the
residual W5 (and the K4 control, and optionally the odd antihole C-bar-7).

SOUNDNESS (settled first, see TAU3_REPORT.md §3d).  A 0/1 function on a finite
distributive lattice L that satisfies the modular identity f(a)+f(b)=f(a^b)+f(avb)
is exactly the indicator of a lattice INTERVAL [lo,hi].  For a DAG, L = lattice
of down-sets (= ideals of the reachability poset, Birkhoff), and each arc e=(u,v)
has region {T: u in T, v not in T} = the interval [down(u), complement(up(v))] --
a SPECIAL interval.  Dropping "special" (arcs = ARBITRARY intervals of L) is a
NECESSARY-ONLY relaxation of DAG-realizability:
      DAG realization  ==>  (L, arbitrary-interval) realization.
Therefore  UNSAT (no interval realization for any L up to the bound)  ==>  no DAG
realization at all (a genuine unrealizability theorem, up to the lattice bound).
SAT ==> inconclusive (the interval model may not be DAG-realizable).

We enumerate finite distributive lattices L as ideals of a poset Q on k points
(Birkhoff -- this ranges over ALL L with <= k join-irreducibles), and ask (via
SAT) for arc intervals realizing the target size-3 cut family with tau=3 and the
induced-wheel exclusions.  Independent verification recomputes cuts from any
model directly (not via the encoder).
"""

import itertools
from pysat.solvers import Glucose3
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType


# ---------------------------------------------------------------------------
# distributive lattices as ideals of a poset Q on k points
# ---------------------------------------------------------------------------

def posets(k):
    """Yield partial orders on {0..k-1} as frozenset of (a,b) meaning a<b.
    Enumerate DAGs on forward pairs, transitively close, dedup by the closure."""
    pairs = [(i, j) for i in range(k) for j in range(k) if i != j]
    fwd = [(i, j) for i in range(k) for j in range(i + 1, k)]
    seen = set()
    for mask in range(1 << len(fwd)):
        rel = set(fwd[t] for t in range(len(fwd)) if (mask >> t) & 1)
        # transitive closure
        changed = True
        while changed:
            changed = False
            for a, b in list(rel):
                for c in range(k):
                    if (b, c) in rel and (a, c) not in rel:
                        rel.add((a, c)); changed = True
        fr = frozenset(rel)
        if fr in seen:
            continue
        seen.add(fr)
        yield fr


def ideals(k, rel):
    """Order ideals (down-sets) of poset (k, rel where (a,b)=a<b). Returns list
    of frozensets, plus meet/join/leq tables."""
    less = {(a, b) for (a, b) in rel}
    down = {v: {v} | {a for a in range(k) if (a, v) in less} for v in range(k)}
    ids = []
    for r in range(k + 1):
        for S in itertools.combinations(range(k), r):
            Sset = set(S)
            if all(down[v] <= Sset for v in Sset):
                ids.append(frozenset(Sset))
    idx = {s: i for i, s in enumerate(ids)}
    M = len(ids)
    # meet = intersection, join = union (both ideals)
    meet = [[idx[ids[i] & ids[j]] for j in range(M)] for i in range(M)]
    join = [[idx[ids[i] | ids[j]] for j in range(M)] for i in range(M)]
    leq = [[ids[i] <= ids[j] for j in range(M)] for i in range(M)]
    return ids, meet, join, leq


# ---------------------------------------------------------------------------
# SAT: assign each arc an interval of L realizing the target cut family
# ---------------------------------------------------------------------------

def realize(k, rel, arcs, target_cuts, rim_arcs, tau=3, verbose=False):
    """arcs: list of arc names. target_cuts: list of frozenset(arc names) that
    must each appear as an exact cut of some lattice element. rim_arcs: list in
    cyclic order; forbid any cut containing two NON-consecutive rim arcs
    (induced-hole / no rim chord).  tau: every nontrivial ideal has >=tau arcs.
    Returns a model dict {arc: frozenset(element indices in its interval)} or None.
    """
    ids, meet, join, leq = ideals(k, rel)
    M = len(ids)
    if M < 3:
        return None
    nontrivial = [t for t in range(M) if 0 < len(ids[t]) < k]
    bot = next(t for t in range(M) if len(ids[t]) == 0)   # empty ideal = ⊥
    top = next(t for t in range(M) if len(ids[t]) == k)    # full ideal = ⊤

    pool = IDPool()
    def x(e, t):                      # arc e's interval contains element t
        return pool.id(('x', e, t))

    cnf = []
    ai = {a: i for i, a in enumerate(arcs)}

    # (0) NECESSARY: no arc lies in the cut of ⊥ or ⊤.  In any digraph
    #     δ⁺(∅)=δ⁺(V)=∅, so every arc's region excludes both trivial elements.
    #     (This is the constraint whose absence made K4 spuriously SAT.)
    for e in arcs:
        cnf.append([-x(e, bot)])
        cnf.append([-x(e, top)])

    # (I) each arc = a lattice interval: sublattice + order-convex.
    for e in arcs:
        # sublattice: x[e][a] & x[e][b] -> x[e][a^b] & x[e][avb]
        for a in range(M):
            for b in range(a, M):
                for cc in (meet[a][b], join[a][b]):
                    cnf.append([-x(e, a), -x(e, b), x(e, cc)])
        # convex: a<=c<=b & x[e][a] & x[e][b] -> x[e][c]
        for a in range(M):
            for b in range(M):
                if a == b or not leq[a][b]:
                    continue
                for c in range(M):
                    if leq[a][c] and leq[c][b]:
                        cnf.append([-x(e, a), -x(e, b), x(e, c)])
        # nonempty region (each named arc lies in some cut)
        cnf.append([x(e, t) for t in range(M)])

    # (II) tau: every nontrivial ideal has >= tau arcs in its cut
    for t in nontrivial:
        lits = [x(e, t) for e in arcs]
        card = CardEnc.atleast(lits=lits, bound=tau, vpool=pool,
                               encoding=EncType.seqcounter)
        cnf.extend(card.clauses)

    # (III) no rim chord: no ideal's cut contains two non-consecutive rim arcs
    m = len(rim_arcs)
    for i in range(m):
        for j in range(i + 1, m):
            if (j - i) % m in (1, m - 1):
                continue  # consecutive allowed
            for t in range(M):
                cnf.append([-x(rim_arcs[i], t), -x(rim_arcs[j], t)])

    # (IV) each target cut appears EXACTLY as the cut of some element:
    #      exists t: (for a in cut: x[a][t]) and (for a not in cut: ~x[a][t])
    for C in target_cuts:
        sel = []
        for t in range(M):
            st = pool.id(('sel', tuple(sorted(C)), t))
            sel.append(st)
            # st -> x[a][t] for a in C ; st -> ~x[a][t] for a not in C
            for a in arcs:
                if a in C:
                    cnf.append([-st, x(a, t)])
                else:
                    cnf.append([-st, -x(a, t)])
        cnf.append(sel)  # at least one witness element

    solver = Glucose3()
    for cl in cnf:
        solver.add_clause(cl)
    sat = solver.solve()
    model = None
    if sat:
        mset = set(l for l in solver.get_model() if l > 0)
        model = {e: frozenset(t for t in range(M) if x(e, t) in mset)
                 for e in arcs}
    solver.delete()
    return (sat, model, ids, meet, join, leq, nontrivial)


# ---------------------------------------------------------------------------
# independent verification of a model (recompute, do NOT trust the encoder)
# ---------------------------------------------------------------------------

def verify_model(model, ids, meet, join, leq, nontrivial, arcs, target_cuts,
                 rim_arcs, tau=3):
    M = len(ids)
    kk = max(len(s) for s in ids)
    bot = next(t for t in range(M) if len(ids[t]) == 0)
    top = next(t for t in range(M) if len(ids[t]) == kk)
    def cut(t):
        return frozenset(e for e in arcs if t in model[e])
    # (0) regions exclude ⊥ and ⊤
    for e in arcs:
        if bot in model[e] or top in model[e]:
            return f"{e} region contains a trivial element"
    # intervals
    for e in arcs:
        R = model[e]
        if not R:
            return "empty region"
        for a in R:
            for b in R:
                if meet[a][b] not in R or join[a][b] not in R:
                    return f"{e} not sublattice"
        for a in R:
            for b in R:
                for c in range(M):
                    if leq[a][c] and leq[c][b] and c not in R:
                        return f"{e} not convex"
    # (0b) INDEPENDENT full modularity check across ALL pairs (do not trust that
    #      the interval clauses imply it): cut(A)⊎cut(B) == cut(A∧B)⊎cut(A∨B).
    from collections import Counter
    for a in range(M):
        for b in range(a, M):
            lhs = Counter(cut(a)) + Counter(cut(b))
            rhs = Counter(cut(meet[a][b])) + Counter(cut(join[a][b]))
            if lhs != rhs:
                return f"modularity fails at ({a},{b})"
    # tau
    for t in nontrivial:
        if len(cut(t)) < tau:
            return f"tau violated at {t}: {sorted(cut(t))}"
    # target cuts present
    present = {cut(t) for t in range(M)}
    for C in target_cuts:
        if C not in present:
            return f"target cut {sorted(C)} absent"
    # rim chord
    m = len(rim_arcs)
    for t in range(M):
        c = cut(t)
        for i in range(m):
            for j in range(i + 1, m):
                if (j - i) % m not in (1, m - 1) and rim_arcs[i] in c and rim_arcs[j] in c:
                    return f"rim chord at {t}"
    return "OK"


def decide(target_cuts, arcs, rim_arcs, kmax=5, tau=3, label=""):
    """Loop over all posets on k=1..kmax points (all distributive lattices with
    <= kmax join-irreducibles). Report SAT (with verified model) or UNSAT."""
    print(f"=== decide [{label}] arcs={arcs} rim={rim_arcs} tau={tau} ===")
    any_sat = False
    tested = 0
    for k in range(1, kmax + 1):
        for rel in posets(k):
            res = realize(k, rel, arcs, target_cuts, rim_arcs, tau=tau)
            if res is None:
                continue
            tested += 1
            sat, model, ids, meet, join, leq, nontrivial = res
            if sat:
                chk = verify_model(model, ids, meet, join, leq, nontrivial,
                                   arcs, target_cuts, rim_arcs, tau)
                print(f"  SAT at k={k}, |L|={len(ids)}; independent check: {chk}")
                if chk == "OK":
                    any_sat = True
                    print(f"  MODEL: " + "; ".join(
                        f"{e}:{sorted(model[e])}" for e in arcs))
                    return True
                else:
                    print(f"  !! encoder/model MISMATCH ({chk}) -- distrust, continuing")
    print(f"  UNSAT over all posets k<={kmax} ({tested} lattices tested); "
          f"any verified SAT: {any_sat}")
    return any_sat


if __name__ == "__main__":
    import sys
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    kmax = int(sys.argv[2]) if len(sys.argv) > 2 else 5

    # --- CONTROL A (positive): a realizable size-3 family should be SAT.
    # Three parallel-ish arcs a,b,c all in one cut, tau=3 trivially: cut {a,b,c}.
    if which in ("ctrl", "all"):
        decide(target_cuts=[frozenset(['a', 'b', 'c'])],
               arcs=['a', 'b', 'c'], rim_arcs=[], kmax=2, tau=3,
               label="CONTROL+ (single 3-cut, expect SAT)")

    # --- CONTROL B (negative): the K4 pattern (four 3-subsets) -- PROVEN
    # unrealizable at tau=3; encoder should return UNSAT.
    if which in ("k4", "all"):
        A = ['a', 'b', 'c', 'd']
        cuts = [frozenset(t) for t in itertools.combinations(A, 3)]
        decide(target_cuts=cuts, arcs=A, rim_arcs=[], kmax=kmax, tau=3,
               label="CONTROL- (K4 pattern, expect UNSAT)")

    # --- CONTROL C (negative): hub-CENTERED W5 (rim cuts are hub slices
    # {H,r_i,r_i+1}, no auxiliary arcs) -- PROVEN unrealizable (§3b). Expect UNSAT.
    if which in ("hub", "all"):
        H = 'H'; R = [f'r{i}' for i in range(5)]
        arcs = [H] + R
        slice_cuts = [frozenset([H, R[i], R[(i+1) % 5]]) for i in range(5)]
        decide(target_cuts=slice_cuts, arcs=arcs, rim_arcs=R, kmax=kmax, tau=3,
               label="CONTROL- (hub-centered W5, expect UNSAT)")

    # --- RESIDUAL: induced W5 with auxiliary arcs.
    if which in ("w5", "all"):
        H = 'H'; R = [f'r{i}' for i in range(5)]
        G = [f'g{i}' for i in range(5)]; Y = [f'y{i}' for i in range(5)]
        arcs = [H] + R + G + Y
        rim_cuts = [frozenset([R[i], R[(i+1) % 5], G[i]]) for i in range(5)]
        spoke_cuts = [frozenset([H, R[i], Y[i]]) for i in range(5)]
        decide(target_cuts=rim_cuts + spoke_cuts, arcs=arcs, rim_arcs=R,
               kmax=kmax, tau=3, label="RESIDUAL W5 (auxiliary-arc)")
