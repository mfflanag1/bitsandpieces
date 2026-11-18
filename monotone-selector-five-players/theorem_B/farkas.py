"""2026-11-14d. Farkas certificates for (c*_{i*}) cases over the exact cone (no caps, no monotonicity).
Cone K(BL, j): variables v^a(S) (a = 0..4, S = 1..31) and witness core points x^{a,S} in R^5 (S proper):
  E1(a,S): x^{a,S}(N) - v^a(N) = 0      E2(a,S): x^{a,S}(S) - v^a(S) = 0
  W(a,S,U): v^a(U) - x^{a,S}(U) <= 0  (U proper, U != S)          [v^a exact]
  P1(j',k,U): v^{j'}(U) - v^{2+k}(U) <= 0 (U >= B_{j'k}, U = N included)
  P2(j',k,U): v^{2+k}(U) - v^{j'}(U) = 0  (U not >= B_{j'k})
  G(j): v^j(N) - v^{1-j}(N) <= 0                                   [r_j has the smaller grand worth]
A certificate for a case is a multiplier vector y (>= 0 on <= rows) with sum_r y_r row_r = c, where c is
the excess functional; then excess <= 0 on K.  Floats (HiGHS) find y; Fractions verify it."""
import numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from common import N, P, arcs

VN = 155; XN = 750; NV = VN + XN
vi = lambda a, S: a * 31 + (S - 1)
xi = lambda a, S, p: VN + (a * 30 + (S - 1)) * 5 + p


def rows(BL, j):
    """list of (label, kind, {var: coeff}) ; kind 'eq' or 'le'."""
    out = []
    for a in range(5):
        for S in P:
            out.append((('E1', a, S), 'eq', {**{xi(a, S, p): 1 for p in range(5)}, vi(a, N): -1}))
            out.append((('E2', a, S), 'eq', {**{xi(a, S, p): 1 for p in range(5) if S >> p & 1}, vi(a, S): -1}))
            for U in P:
                if U != S:
                    out.append((('W', a, S, U), 'le', {**{xi(a, S, p): -1 for p in range(5) if U >> p & 1}, vi(a, U): 1}))
    for s, t, B in arcs(BL):
        for U in range(1, 32):
            if U & B == B: out.append((('P1', s, t - 2, U), 'le', {vi(s, U): 1, vi(t, U): -1}))
            else: out.append((('P2', s, t - 2, U), 'eq', {vi(t, U): 1, vi(s, U): -1}))
    out.append((('G', j), 'le', {vi(j, N): 1, vi(1 - j, N): -1}))
    return out


def objective(case, istar, j):
    """excess functional as {var: Fraction}."""
    c = {}
    add = lambda k, x: c.__setitem__(k, c.get(k, F(0)) + x)
    for S, l, a in case:
        add(vi(a, S), l)
        if S >> istar & 1:
            add(vi(a, N), -l); add(vi(j, N), l)
    add(vi(j, N), F(-1))
    return {k: x for k, x in c.items() if x != 0}


class Solver:
    def __init__(self, BL, j):
        self.R = rows(BL, j)
        I, J, V = [], [], []
        for r, (_, _, d) in enumerate(self.R):
            for k, x in d.items(): I.append(k); J.append(r); V.append(float(x))
        self.AT = coo_matrix((V, (I, J)), shape=(NV, len(self.R))).tocsr()  # A^T: vars x rows
        self.bounds = [(0, None) if kind == 'le' else (None, None) for _, kind, _ in self.R]
        self.cost = np.array([1.0 if kind == 'le' else 0.0 for _, kind, _ in self.R])

    def certify(self, c):
        """Return ('cert', {row index: Fraction}) or ('fail', info)."""
        b = np.zeros(NV)
        for k, x in c.items(): b[k] = float(x)
        r = linprog(self.cost, A_eq=self.AT, b_eq=b, bounds=self.bounds, method='highs')
        if r.status != 0:
            return 'fail', dict(status=int(r.status), msg=r.message)
        for den in (10**4, 10**6, 10**8):
            y = {i: F(val).limit_denominator(den) for i, val in enumerate(r.x) if abs(val) > 1e-10}
            if self.check(y, c): return 'cert', y
        return 'fail', dict(status='rounding')

    def check(self, y, c):
        tot = {}
        for i, yv in y.items():
            lab, kind, d = self.R[i]
            if kind == 'le' and yv < 0: return False
            for k, x in d.items(): tot[k] = tot.get(k, F(0)) + yv * x
        keys = set(tot) | set(c)
        return all(tot.get(k, F(0)) == c.get(k, F(0)) for k in keys)

    def violate(self, c):
        """Float primal: max c.z over K with |v| <= 1 (witnesses |x| <= 4); returns (value, z)."""
        A = self.AT.T.tocsr()
        eqi = [r for r, (_, kind, _) in enumerate(self.R) if kind == 'eq']
        lei = [r for r, (_, kind, _) in enumerate(self.R) if kind == 'le']
        cc = np.zeros(NV)
        for k, x in c.items(): cc[k] = -float(x)
        r = linprog(cc, A_ub=A[lei], b_ub=np.zeros(len(lei)), A_eq=A[eqi], b_eq=np.zeros(len(eqi)),
                    bounds=[(-1, 1)] * VN + [(-4, 4)] * XN, method='highs')
        return -r.fun, r.x
