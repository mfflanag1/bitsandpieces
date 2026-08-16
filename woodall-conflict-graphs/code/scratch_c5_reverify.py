"""Independent re-verification of C5 profile-relaxation UNSAT at N=11,
using a DIFFERENT SAT backend (cadical153) than the original Glucose3 run.
Same sound clause generation (holes by he-selector); only the solver differs.
"""
import itertools, sys, time
from pysat.solvers import Solver
from oddhole_exact import OddHoleEncoder


def solve_profile_relax_solver(m, N, solver_name='cadical153', time_budget=4000):
    enc = OddHoleEncoder(m, N, symbreak=True)
    solver = Solver(name=solver_name)
    for c in enc.clauses:
        solver.add_clause(c)
    def adj(i, k):
        d = (i - k) % m
        return d == 1 or d == m - 1
    t0 = time.time(); rounds = 0
    while True:
        rounds += 1
        if time.time() - t0 > time_budget:
            return ('TIMEOUT', rounds)
        if not solver.solve():
            return ('UNSAT', rounds)
        model = solver.get_model(); mset = set(l for l in model if l > 0)
        D, _, hole_idx, hole_uw = enc.model_to_dag(model)
        prof = {v: frozenset(j for j in range(m) if enc.p(v, j) in mset) for v in range(N)}
        hole_arc_label = {hole_uw[i]: i for i in range(m) if hole_uw[i] is not None}
        arcs = []
        for (u, w) in D.arcs:
            cv = prof[u] - prof[w]
            if not cv:
                continue
            lab = ('h', hole_arc_label[(u, w)]) if (u, w) in hole_arc_label else ('g',)
            arcs.append((prof[u], prof[w], lab))
        nodes = sorted(set([a[0] for a in arcs] + [a[1] for a in arcs]))
        idx = {x: i for i, x in enumerate(nodes)}; n = len(nodes)
        ap = [(idx[t], idx[h], lab) for (t, h, lab) in arcs]
        tau_viols = set(); chord_viols = set()
        for mask in range(1, (1 << n) - 1):
            ok = True
            for (ti, hi, lab) in ap:
                if (mask >> hi) & 1 and not ((mask >> ti) & 1):
                    ok = False; break
            if not ok:
                continue
            leaving = [lab for (ti, hi, lab) in ap if ((mask >> ti) & 1) and not ((mask >> hi) & 1)]
            c = len(leaving)
            Bset = set(nodes[i] for i in range(n) if (mask >> i) & 1)
            X = frozenset(v for v in range(N) if prof[v] in Bset)
            if not (0 < len(X) < N):
                continue
            if c < 3:
                tau_viols.add(X)
            if c == 3:
                hs = [lab[1] for lab in leaving if lab[0] == 'h']
                for a, b in itertools.combinations(hs, 2):
                    if not adj(a, b):
                        chord_viols.add((X, a, b))
        if not tau_viols and not chord_viols:
            return ('SAT', rounds)
        for X in tau_viols:
            for cl in enc._tau_clauses(X):
                solver.add_clause(cl)
        for (X, i, k) in chord_viols:
            for cl in enc._induced_clauses(X, i, k):
                solver.add_clause(cl)


if __name__ == "__main__":
    m = int(sys.argv[1]); N = int(sys.argv[2])
    name = sys.argv[3] if len(sys.argv) > 3 else 'cadical153'
    t0 = time.time()
    st, rnd = solve_profile_relax_solver(m, N, solver_name=name)
    print(f"[REVERIFY {name}] C_{m} profile-relax N={N}: {st} (rounds={rnd}, {time.time()-t0:.0f}s)", flush=True)
