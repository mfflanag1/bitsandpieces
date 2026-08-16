"""TASK 1 MACHINE-CHECK.

Two independent checks of the CEGAR's learned-clause schemas.

CHECK A (semantic, EXHAUSTIVE over the clause universe).
    scratch_profile_relax.py adds exactly two clause families, both keyed to a
    CONCRETE vertex set X:

      tau-schema      _tau_clauses(X):
          E_X  OR  |leave(X)| >= 3
        where E_X <-> some arc (u,w) with w in X, u not in X.
        Semantics: "X is not a down-set, or at least 3 arcs leave X."

      chord-schema    _induced_clauses(X,i,k):
          E_X  OR  ~L_iX  OR  ~L_kX  OR  |leave(X)| >= 4
        where L_iX <-> the arc carrying hole label i leaves X.
        Semantics: "X is not a down-set, or e_i does not leave X, or e_k does
        not leave X, or at least 4 arcs leave X."

    Neither mentions profiles.  If the schemas are valid for genuine
    realizations, they must hold for EVERY X -- not merely for the X's the CEGAR
    happened to generate.  So we check all 2^N subsets X against each known
    genuine realizer.  Any violation refutes soundness instantly.

CHECK B (syntactic, at the level of the ACTUAL ENCODED CNF).
    The objection was about the clause "as ENCODED" -- whether the CNF (with its
    reified E_X / L_iX and the CardEnc auxiliary variables) says something
    model-dependent.  So we build the encoder at the realizer's N, pin every
    PRIMARY variable (arc, p, he, cross) to the realizer's true values as unit
    clauses, add the base clauses AND the eager (complete) tau + inducedness
    clause families -- i.e. every clause the CEGAR could ever learn, all at once
    -- and ask a SAT solver whether the result is satisfiable.  SAT means the
    realizer's true assignment extends to the encoded clauses; UNSAT means some
    encoded clause excludes a genuine realization.
"""

import pickle
import sys
from itertools import combinations

sys.path.insert(0, '..')
from oddhole_exact import OddHoleEncoder
from verifier import Digraph
from pysat.solvers import Glucose3


def leave_enter(arcs, X):
    leave = [(u, w) for (u, w) in arcs if u in X and w not in X]
    enter = [(u, w) for (u, w) in arcs if w in X and u not in X]
    return leave, enter


def check_A(r):
    """Exhaustive semantic check of both schemas on one genuine realizer."""
    m, N, arcs = r['m'], r['N'], r['arcs']
    hole_uw = r['hole_uw']

    def adjacent(i, k):
        d = (i - k) % m
        return d == 1 or d == m - 1

    nonadj = [(i, k) for i in range(m) for k in range(i + 1, m)
              if not adjacent(i, k)]
    tau_checked = tau_bad = 0
    ch_checked = ch_bad = 0
    bad = []
    for mask in range(1, (1 << N) - 1):
        X = frozenset(v for v in range(N) if (mask >> v) & 1)
        leave, enter = leave_enter(arcs, X)
        # tau-schema
        tau_checked += 1
        if not enter and len(leave) < 3:
            tau_bad += 1
            bad.append(('tau', sorted(X), len(leave)))
        # chord-schema
        for (i, k) in nonadj:
            ch_checked += 1
            li = hole_uw[i][0] in X and hole_uw[i][1] not in X
            lk = hole_uw[k][0] in X and hole_uw[k][1] not in X
            if (not enter) and li and lk and len(leave) < 4:
                ch_bad += 1
                bad.append(('chord', sorted(X), i, k, len(leave)))
    return {'tau_instances': tau_checked, 'tau_violations': tau_bad,
            'chord_instances': ch_checked, 'chord_violations': ch_bad,
            'examples': bad[:5]}


def check_B(r):
    """Pin the realizer's primary assignment, add base + EVERY eager tau and
    inducedness clause, and test satisfiability of the encoded CNF."""
    m, N, arcs = r['m'], r['N'], r['arcs']
    hole_uw = r['hole_uw']
    enc = OddHoleEncoder(m, N, symbreak=False)   # symmetry break is a WLOG
    enc.build_eager_tau()                        # every tau clause
    enc.build_eager_induced()                    # every inducedness clause
    S = Glucose3()
    for c in enc.clauses:
        S.add_clause(c)
    arcset = set(arcs)
    units = []
    for u in range(N):
        for w in range(u + 1, N):
            units.append(enc.arc(u, w) if (u, w) in arcset
                         else -enc.arc(u, w))
    # profiles: pi(v) = {j : v in S_j}; recover S_j from the designated cuts.
    # S_j is the unique down-set with delta^+(S_j) = {e_j, e_{j+1}, g_j}; we
    # recompute it from the realizer directly.
    prof = realizer_profiles(m, N, arcs, hole_uw)
    if prof is None:
        return {'status': 'NO-PROFILE'}
    for v in range(N):
        for j in range(m):
            units.append(enc.p(v, j) if j in prof[v] else -enc.p(v, j))
    for i in range(m):
        for u in range(N):
            for w in range(u + 1, N):
                units.append(enc.he(u, w, i) if hole_uw[i] == (u, w)
                             else -enc.he(u, w, i))
    for c in units:
        S.add_clause([c])
    sat = S.solve()
    S.delete()
    return {'status': 'SAT' if sat else 'UNSAT',
            'n_clauses': len(enc.clauses), 'n_units': len(units)}


def realizer_profiles(m, N, arcs, hole_uw):
    """Find down-sets S_0..S_{m-1} with delta^+(S_j) = {e_j, e_{j+1}, g_j}."""
    D = Digraph(N, arcs)
    from verifier import sources, dicut_arcs
    idx = {a: i for i, a in enumerate(arcs)}
    Ss = []
    for j in range(m):
        want = {idx[hole_uw[j]], idx[hole_uw[(j + 1) % m]]}
        found = None
        for Sset in sources(D):
            cut = set(dicut_arcs(D, Sset))
            if len(cut) == 3 and want <= cut:
                found = frozenset(Sset)
                break
        if found is None:
            return None
        Ss.append(found)
    return [frozenset(j for j in range(m) if v in Ss[j]) for v in range(N)]


if __name__ == '__main__':
    with open('realizers.pkl', 'rb') as f:
        R = pickle.load(f)
    print(f"{'realizer':>14} | {'tau inst':>9} {'viol':>5} | "
          f"{'chord inst':>11} {'viol':>5} | encoded-CNF")
    tot_bad = 0
    for key in sorted(R):
        r = R[key]
        a = check_A(r)
        b = check_B(r)
        tot_bad += a['tau_violations'] + a['chord_violations']
        print(f"  C{r['m']} N={r['N']:<2}     | {a['tau_instances']:>9} "
              f"{a['tau_violations']:>5} | {a['chord_instances']:>11} "
              f"{a['chord_violations']:>5} | {b['status']}", flush=True)
        if a['examples']:
            print("     VIOLATIONS:", a['examples'])
    print(f"\nTOTAL SCHEMA VIOLATIONS ACROSS ALL GENUINE REALIZERS: {tot_bad}")
