"""CRITICAL CONTROL for the P_m decider.

The P_5 INFEASIBLE verdict is only worth anything if the encoder provably does
NOT reject genuine configurations.  So: take the P_m configurations that the
GENUINE even-hole realizers actually realise (extract_Hm.py), pin their tail
profiles into the corresponding PmInstance as unit clauses, and check that the
static CNF is satisfiable.  UNSAT here would mean the static necessary
conditions are over-strong and every INFEASIBLE verdict is worthless."""
import pickle
import sys

from pysat.solvers import Glucose3

import pm_sat
from extract_Hm import config_of, setstr
from pm_enum import Config


def validate(m, arcs, gen_order=2):
    """arcs: [(tail, head, hole_label or None)] from a genuine realizer."""
    blocks = sorted(t & ~h for (t, h, l) in arcs if l is None)
    # the instance's arc order is e_0..e_{m-1} then the g-arcs in block order
    inst = pm_sat.PmInstance(m, blocks, gen_order=gen_order)
    tails = [None] * inst.n
    for (t, h, l) in arcs:
        if l is not None:
            tails[l] = t
        else:
            cv = t & ~h
            tails[m + blocks.index(cv)] = t
    if any(x is None for x in tails):
        return 'ARC-MAPPING-FAILED', None
    S = Glucose3()
    for c in inst.clauses:
        S.add_clause(c)
    for a in range(inst.n):
        for j in range(m):
            S.add_clause([inst.t(a, j) if (tails[a] >> j) & 1
                          else -inst.t(a, j)])
    ok = S.solve()
    S.delete()
    # and independently: does the exact checker agree the config is feasible?
    exact, info = Config(m, arcs).full_check()
    return ('SAT' if ok else 'UNSAT'), (exact, info)


if __name__ == '__main__':
    with open('realizers.pkl', 'rb') as f:
        R = pickle.load(f)
    seen = set()
    print(f"{'config':>12} | static CNF | exact check | tau")
    allok = True
    for key in sorted(R):
        c = config_of(R[key])
        if c is None:
            continue
        m, arcs, _ = c
        sig = (m, tuple(sorted((t, h, -1 if l is None else l)
                               for (t, h, l) in arcs)))
        if sig in seen:
            continue
        seen.add(sig)
        st, res = validate(m, arcs)
        exact, info = res
        flag = '' if (st == 'SAT' and exact) else '   <<<< FAILURE'
        if flag:
            allok = False
        print(f"  C{m} N={R[key]['N']:<2}     | {st:>10} | {str(exact):>11} | "
              f"{info.get('tau')}{flag}")
    print("\nENCODER CONTROL:", "PASS" if allok else "FAIL")
