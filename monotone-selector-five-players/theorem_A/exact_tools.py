"""Exact-certificate helpers for TU games (session 2026-11-13).

Floats (scipy HiGHS) are used only to *find* a vertex / dual support; every
returned object is a Fraction vector that the caller verifies exactly with the
`verify_*` functions below (pure Fraction arithmetic, no floats).

Players are 0..n-1; a coalition is a bitmask 1..2^n-1. A game is a dict
mask -> Fraction.
"""
from fractions import Fraction as F
import numpy as np
import sympy
from scipy.optimize import linprog


def members(m, n):
    return [i for i in range(n) if m >> i & 1]


def masks(n):
    return list(range(1, 1 << n))


def sub_masks(T):
    """Nonempty submasks of T."""
    s = T
    out = []
    while s:
        out.append(s)
        s = (s - 1) & T
    return out


def _rat(x, den=10**6):
    return F(x).limit_denominator(den)


def _exact_solve(rows, rhs, ncols):
    """Any exact solution of rows * y = rhs (free params 0); None if inconsistent."""
    A = sympy.Matrix([[sympy.Rational(a.numerator, a.denominator) for a in r] for r in rows])
    b = sympy.Matrix([sympy.Rational(a.numerator, a.denominator) for a in rhs])
    try:
        sol, params = A.gauss_jordan_solve(b)
    except ValueError:
        return None
    sol = sol.subs({p: 0 for p in params})
    return [F(int(sympy.fraction(s)[0]), int(sympy.fraction(s)[1])) for s in sol]


# ---------------------------------------------------------------- core LPs
def core_lp(v, n, T, c):
    """min c.x over core of subgame on T (x indexed over all n, zero off T).
    Returns (status, x_exact, dual) where dual = dict mask->Fraction y>=0 for proper
    submasks and 'z' for T, certifying c.x >= sum y_S v(S) + z v(T) via
    sum_S y_S 1_S + z 1_T = c on T. Exactness of both is checked by verify_core_opt."""
    pl = members(T, n)
    subs = [S for S in sub_masks(T) if S != T]
    A = np.array([[-1.0 if S >> p & 1 else 0.0 for p in pl] for S in subs]) if subs else None
    b = np.array([-float(v[S]) for S in subs]) if subs else None
    r = linprog([float(c[p]) for p in pl], A_ub=A, b_ub=b, A_eq=[[1.0] * len(pl)],
                b_eq=[float(v[T])], bounds=[(None, None)] * len(pl), method="highs")
    if r.status != 0:
        return r.status, None, None
    # exact primal: solve on active constraints
    act = [k for k, S in enumerate(subs) if abs(-A[k] @ r.x - float(v[S])) < 1e-7]
    rows = [[F(1)] * len(pl)] + [[F(1) if S >> p & 1 else F(0) for p in pl] for S in (subs[k] for k in act)]
    rhs = [v[T]] + [v[subs[k]] for k in act]
    xs = _exact_solve(rows, rhs, len(pl))
    x = [F(0)] * n
    if xs is not None:
        for p, val in zip(pl, xs):
            x[p] = val
    # exact dual: support = nonzero marginals
    marg = r.ineqlin.marginals if subs else []
    supp = [k for k in range(len(subs)) if abs(marg[k]) > 1e-9]
    cols = [subs[k] for k in supp] + [T]
    # equations: for each p in pl: sum_{S in supp, p in S} y_S + z = c_p
    rows = [[F(1) if (S >> p & 1) else F(0) for S in cols] for p in pl]
    ys = _exact_solve(rows, [F(c[p]) for p in pl], len(cols))
    dual = None
    if ys is not None:
        dual = {S: y for S, y in zip(cols[:-1], ys[:-1])}
        dual['z'] = ys[-1]
    return 0, x, dual


def verify_core_point(v, n, T, x):
    pl = members(T, n)
    if sum(x[p] for p in pl) != v[T]:
        return False
    return all(sum(x[p] for p in members(S, n)) >= v[S] for S in sub_masks(T) if S != T)


def verify_lower_bound(v, n, T, c, dual):
    """Exact check that min_{x in core(v|T)} c.x >= value; returns value or None."""
    if dual is None:
        return None
    z = dual['z']
    ys = {S: y for S, y in dual.items() if S != 'z'}
    if any(y < 0 for y in ys.values()):
        return None
    if any(S & ~T for S in ys):
        return None
    for p in members(T, n):
        if sum(y for S, y in ys.items() if S >> p & 1) + z != c[p]:
            return None
    return sum(y * v[S] for S, y in ys.items()) + z * v[T]


def certified_min(v, n, T, c):
    """(value, x, dual) with value = min c.x over core(v|T), both sides exact; or None."""
    st, x, dual = core_lp(v, n, T, c)
    if st != 0 or x is None:
        return None
    lb = verify_lower_bound(v, n, T, c, dual)
    if not verify_core_point(v, n, T, x):
        return None
    val = sum(c[p] * x[p] for p in members(T, n))
    if lb is None or lb != val:
        return None
    return val, x, dual


def unit(n, i, s=1):
    c = [F(0)] * n
    c[i] = F(s)
    return c


def indicator(n, S, s=1):
    return [F(s) if S >> p & 1 else F(0) for p in range(n)]
