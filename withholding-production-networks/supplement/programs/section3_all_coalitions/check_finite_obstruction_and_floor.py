#!/usr/bin/env python3
"""Checks for Proposition 3.3 (finite obstruction) and Proposition 5.1(b) (floor).

NOT a proof.  Requires numpy and scipy (linprog, HiGHS).

Part 1.  Proposition 3.3.  (a) Exact rational check that combining
      2b >= 1 - eta/(t-1)   and   (d-1) b <= m eta/(m-1),  m = (d-1)t,
gives eta >= (t-1)((d-1)t-1)/(2t^2+(d-3)t-1).  (b) An LP in the symmetric
payments used in the proof (a, b, w at P0; group payment G at P1; p, q at P2)
with exactly the inequalities the proof invokes.  Its minimum factor is never
below the displayed bound, equals it for d >= 3, and for d = 2 equals the slightly
larger value 1 + (t-1)/(2t): when d = 2 the first coverage inequality reads 2b >= 1,
which is stronger than the inequality 2b >= 1 - eta/(t-1) used in the proof.  (c) For small cases, the full LP over ALL rules restricted
to the three profiles and their coalition/monotonicity constraints is not
attempted; the proof's symmetrisation argument is not checked here.

Part 2.  Proposition 5.1(b).  For g = 2, 3, 4 the pool technology
F(y) = min_j (y_{h_j} + y_{l_j}) with 2g owners: enumerate all coalitions at the
profiles F_j and L_ij, and use LPs over the efficient core to confirm
  - at F_j the core is the single point paying 1 to both owners of pool j;
  - at L_ij the core is {(mu, mu; 1-mu, 1-mu)} on pools i, j and zero elsewhere;
and evaluate the envelope bound 2 + (g-1)/2 for the selectors mu = 0, 1/2, 1 and
for random selectors.
"""
import itertools, json, sys, random
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog

out = {}

# ---------- Part 1
def bound(d, t): return 1 + Fr((t - 1) * ((d - 1) * t - 1), 2 * t * t + (d - 3) * t - 1)
cnt = 0; lp_gap = 0.0; d2 = {}
for d in range(2, 9):
    for t in range(2, 13):
        m = (d - 1) * t
        # eta* solves (d-1)/2 * (1 - eta/(t-1)) = m eta/(m-1)
        eta = Fr(d - 1, 2) / (Fr(m, m - 1) + Fr(d - 1, 2 * (t - 1)))
        assert 1 + eta == bound(d, t), (d, t)
        # LP: variables a, b, w, G, p, q, kappa  (all >= 0); minimise kappa
        A_ub = []; b_ub = []
        def le(coef, rhs): A_ub.append(coef); b_ub.append(rhs)
        le([-(d - 2), -2, 0, 0, 0, 0, 0], -1)                    # (d-2)a + 2b >= 1
        le([(d - 2) * t, 2, t - 1, 0, 0, 0, -1], 0)              # budget at P0
        le([0, 1, t - 1, -1, 0, 0, 0], 0)                        # G >= b + (t-1)w   (DP, P0 -> P1)
        le([0, 0, 0, d - 1, -m, 0, 0], 0)                        # (d-1)G <= m p     (symmetry at P1, DP P1 -> P2)
        le([0, 0, 0, 0, -1, -1, 0], -1)                          # p + q >= 1
        le([0, 0, 0, 0, m, 1, -1], 0)                            # budget at P2
        res = linprog([0, 0, 0, 0, 0, 0, 1], A_ub=A_ub, b_ub=b_ub, bounds=[(0, None)] * 7, method='highs')
        assert res.status == 0
        assert res.fun >= float(bound(d, t)) - 1e-9, (d, t, res.fun)
        if d >= 3: lp_gap = max(lp_gap, abs(res.fun - float(bound(d, t))))
        else:
            assert abs(res.fun - float(1 + Fr(t - 1, 2 * t))) < 1e-9, (t, res.fun)
            d2[t] = (str(bound(2, t)), str(1 + Fr(t - 1, 2 * t)))
        cnt += 1
assert lp_gap < 1e-9, lp_gap
assert bound(2, 2) == Fr(6, 5)
for t in range(2, 50): assert bound(2, t) == 1 + Fr(t - 1, 2 * t + 1)
out['finite_obstruction'] = dict(cases=cnt, max_abs_gap_LP_vs_formula_d_ge_3=lp_gap,
    d2_formula_vs_LP_value_by_t=d2,
    examples={f"d={d},t={t}": str(bound(d, t)) for d, t in [(2, 2), (2, 10), (3, 2), (3, 10), (5, 10)]})

# ---------- Part 2
def pool_value(cap, S, g):
    return min(sum(cap[2 * j + e] for e in (0, 1) if (2 * j + e) in S) for j in range(g))

def core_range(cap, g, obj):
    n = 2 * g; A_ub = []; b_ub = []
    for r in range(1, n):
        for S in itertools.combinations(range(n), r):
            row = [0.0] * n
            for i in S: row[i] = -1.0
            A_ub.append(row); b_ub.append(-pool_value(cap, set(S), g))
    A_eq = [[1.0] * n]; b_eq = [pool_value(cap, set(range(n)), g)]
    lo = linprog(obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=[(0, None)] * n, method='highs')
    hi = linprog([-x for x in obj], A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=[(0, None)] * n, method='highs')
    assert lo.status == 0 and hi.status == 0
    return lo.fun, -hi.fun

floor = {}
for g in (2, 3, 4):
    n = 2 * g; unit = lambda i: [1.0 if k == i else 0.0 for k in range(n)]
    checks = 0
    def cap_F(j): return [1 if (i // 2 == j or i % 2 == 1) else 4 for i in range(n)]          # index 2j = h_j, 2j+1 = l_j
    def cap_L(i_, j): return [1 if (i // 2 in (i_, j) or i % 2 == 1) else 4 for i in range(n)]
    for j in range(g):
        cap = cap_F(j)
        assert pool_value(cap, set(range(n)), g) == 2
        for i in range(n):
            lo, hi = core_range(cap, g, unit(i))
            want = 1.0 if i // 2 == j else 0.0
            assert abs(lo - want) < 1e-8 and abs(hi - want) < 1e-8, (g, j, i, lo, hi)
            checks += 1
    for i_, j in itertools.combinations(range(g), 2):
        cap = cap_L(i_, j)
        assert pool_value(cap, set(range(n)), g) == 2
        hi_, li_, hj_, lj_ = 2 * i_, 2 * i_ + 1, 2 * j, 2 * j + 1
        for i in range(n):
            lo, hi = core_range(cap, g, unit(i))
            if i in (hi_, li_, hj_, lj_): assert abs(lo) < 1e-8 and abs(hi - 1) < 1e-8
            else: assert abs(lo) < 1e-8 and abs(hi) < 1e-8
            checks += 1
        diff = [a - b for a, b in zip(unit(hi_), unit(li_))]
        lo, hi = core_range(cap, g, diff); assert abs(lo) < 1e-8 and abs(hi) < 1e-8       # x_h = x_l in pool i
        diff = [a - b for a, b in zip(unit(hj_), unit(lj_))]
        lo, hi = core_range(cap, g, diff); assert abs(lo) < 1e-8 and abs(hi) < 1e-8       # x_h = x_l in pool j
        summ = [a + b for a, b in zip(unit(hi_), unit(hj_))]
        lo, hi = core_range(cap, g, summ); assert abs(lo - 1) < 1e-8 and abs(hi - 1) < 1e-8  # mu + (1 - mu) = 1
        checks += 3
    # envelope lower bound: for a selector, a_ij = q_{h_i}(L_ij) with a_ij + a_ji = 1
    rnd = random.Random(7 + g); best = []
    for trial in range(200):
        a = {}
        for i_, j in itertools.combinations(range(g), 2):
            mu = rnd.choice([Fr(0), Fr(1, 2), Fr(1), Fr(rnd.randint(0, 100), 100)])
            a[(i_, j)] = mu; a[(j, i_)] = 1 - mu
        tot = [2 + sum(a[(i_, j)] for i_ in range(g) if i_ != j) for j in range(g)]
        assert max(tot) >= 2 + Fr(g - 1, 2)
        best.append(max(tot))
    floor[g] = dict(owners=n, lp_checks=checks, bound_total=str(2 + Fr(g - 1, 2)),
                    factor=str((2 + Fr(g - 1, 2)) / 2), n_plus_6_over_8=str(Fr(n + 6, 8)),
                    min_over_random_selectors_of_max_envelope_total=str(min(best)))
    assert (2 + Fr(g - 1, 2)) / 2 == Fr(n + 6, 8)
out['floor'] = floor
out['status'] = 'PASS'
print(json.dumps(out, indent=1))
if len(sys.argv) > 1: json.dump(out, open(sys.argv[1], 'w'), indent=1)
