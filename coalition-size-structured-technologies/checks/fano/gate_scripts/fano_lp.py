"""Finite-profile LP lower bound for the M=2 projective cap-exchange institution (manuscript Thm 5.1).

Institution: resources = nonzero vectors of F_2^3 (7 rows), activities = lines {a,b,a^b} of the
Fano plane, unit profit; n = 5 fully eligible owners with box [0,1]^7.
Profile class Q: each owner reports 0 or a unit vector e_r (values 0..7) [--class 1], or
additionally a sum of two distinct unit vectors [--class 2].
Any all-profile rule restricted to Q satisfies every constraint below, so the LP optimum is a
valid lower bound on k_s(I) (and on K3(s)). Group averaging (Lemma 5.2) lets us restrict to
equivariant rules under GL(3,2) x S_5; variables are orbits of (profile, distinguished owner).
Certification: rational dual (lower) and primal (upper) certificates checked in Fractions.
"""
import itertools, sys, json
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog

N_OWN = 5
ROWS = list(range(1, 8))
LINES = sorted({tuple(sorted((a, b, a ^ b))) for a in ROWS for b in ROWS if a != b})
assert len(LINES) == 7

def gl32():
    mats = []
    for cols in itertools.product(ROWS, repeat=3):
        img = {}
        ok = True
        for v in range(8):
            w = 0
            for k in range(3):
                if v >> k & 1:
                    w ^= cols[k]
            img[v] = w
        if len(set(img.values())) == 8:
            mats.append(tuple(img[v] for v in range(8)))
    return mats
G0 = gl32(); assert len(G0) == 168

# report values: bitmask over rows 1..7 (bit r-1); class 1: masks with <=1 bit, class 2: <=2 bits
def _mask_img(g, m):
    out = 0
    for r in ROWS:
        if m >> (r - 1) & 1:
            out |= 1 << (g[r] - 1)
    return out
IMG = [[_mask_img(g, m) for m in range(128)] for g in G0]
G = IMG
def mask_img(g, m):
    return g[m]

_Fcache = {}
def F(cap):
    """exact fractional Fano packing value of an integer capacity vector (tuple over rows 1..7)."""
    if cap in _Fcache:
        return _Fcache[cap]
    if sum(1 for c in cap if c > 0) < 3:
        _Fcache[cap] = Fr(0); return Fr(0)
    A = np.zeros((7, 7))
    for j, L in enumerate(LINES):
        for r in L:
            A[r - 1, j] = 1
    res = linprog(-np.ones(7), A_ub=A, b_ub=np.array(cap, float), bounds=(0, None), method="highs")
    val = Fr(-res.fun).limit_denominator(12)
    # exact certification: primal x and dual w rationalised
    x = [Fr(v).limit_denominator(12) for v in res.x]
    w = [Fr(-v).limit_denominator(12) for v in res.ineqlin.marginals]
    assert all(v >= 0 for v in x) and all(v >= 0 for v in w)
    for r in range(7):
        assert sum(x[j] for j in range(7) if A[r, j]) <= cap[r]
    for j, L in enumerate(LINES):
        assert sum(w[r - 1] for r in L) >= 1
    assert sum(x) == val == sum(w[r] * cap[r] for r in range(7)), (cap, x, w)
    _Fcache[cap] = val
    return val

def cap_of(masks):
    return tuple(sum(1 for m in masks if m >> (r - 1) & 1) for r in ROWS)

def canon_profile(p):
    return min(tuple(sorted(mask_img(g, m) for m in p)) for g in G)

_pc = {}
def canon_pointed(p, i):
    key0 = (p[i], tuple(sorted(p[:i] + p[i+1:])))
    if key0 in _pc:
        return _pc[key0]
    _pc[key0] = _canon_pointed(p, i)
    return _pc[key0]

def _canon_pointed(p, i):
    best = None
    for g in G:
        k = (mask_img(g, p[i]), tuple(sorted(mask_img(g, p[j]) for j in range(len(p)) if j != i)))
        if best is None or k < best:
            best = k
    return best

def build(cls, s, out):
    vals = [m for m in range(128) if bin(m).count("1") <= cls]
    reps = sorted({canon_profile(p) for p in itertools.combinations_with_replacement(vals, N_OWN)})
    var = {}
    def v(p, i):
        k = canon_pointed(p, i)
        if k not in var:
            var[k] = len(var) + 1  # index 0 = kappa
        return var[k]
    rows = []  # (dict coeffs, rhs) meaning sum coeff*x >= rhs
    owners = range(N_OWN)
    for h in reps:
        Fh = F(cap_of(h))
        # budget: kappa*F(h) - sum y >= 0
        d = {0: Fh}
        for i in owners:
            d[v(h, i)] = d.get(v(h, i), 0) - 1
        rows.append((d, Fr(0)))
        for r in range(1, N_OWN + 1):
            for C in itertools.combinations(owners, r):
                FC = F(cap_of([h[i] for i in C]))
                if FC > 0:
                    d = {}
                    for i in C:
                        d[v(h, i)] = d.get(v(h, i), 0) + 1
                    rows.append((d, FC))
        # comparisons: changed set D lowers each member to a submask (strictly lower for >=1)
        active = [i for i in owners if h[i]]
        for r in range(1, min(s, len(active)) + 1):
            for D in itertools.combinations(active, r):
                choices = [[sm for sm in range(h[i]) if sm & h[i] == sm] for i in D]  # strict submasks
                for low in itertools.product(*choices):
                    l = list(h)
                    for i, sm in zip(D, low):
                        l[i] = sm
                    l = tuple(l)
                    wd = [h[i] & ~l[i] for i in D]
                    rhs = F(cap_of(wd)) if out else Fr(0)
                    others = [j for j in owners if j not in D]
                    for extra in range(0, s - r + 1):
                        for E in itertools.combinations(others, extra):
                            C = D + E
                            d = {}
                            for i in C:
                                d[v(h, i)] = d.get(v(h, i), 0) + 1
                                d[v(l, i)] = d.get(v(l, i), 0) - 1
                            d = {k: c for k, c in d.items() if c != 0}
                            if d or rhs > 0:
                                rows.append((d, rhs))
    return reps, var, rows

def solve(cls, s, out):
    reps, var, rows = build(cls, s, out)
    nv = len(var) + 1
    from scipy.sparse import lil_matrix
    A = lil_matrix((len(rows), nv))
    b = np.zeros(len(rows))
    for k, (d, rhs) in enumerate(rows):
        for j, c in d.items():
            A[k, j] = -float(c)
        b[k] = -float(rhs)
    c = np.zeros(nv); c[0] = 1
    res = linprog(c, A_ub=A.tocsr(), b_ub=b, bounds=(0, None), method="highs")
    assert res.status == 0, res.message
    lam = [Fr(-m).limit_denominator(10**6) for m in res.ineqlin.marginals]
    lam = [max(Fr(0), x) for x in lam]
    # exact dual check: sum_k lam_k * coeff_kj <= c_j for all j, lower = sum lam_k rhs_k
    colsum = [Fr(0)] * nv
    for (d, rhs), l in zip(rows, lam):
        if l:
            for j, cc in d.items():
                colsum[j] += l * cc
    viol = max(colsum[j] - (1 if j == 0 else 0) for j in range(nv))
    lower = sum(l * rhs for (d, rhs), l in zip(rows, lam))
    if viol > 0:  # scale to restore feasibility (only kappa column has positive cost)
        lower = None
    x = [Fr(t).limit_denominator(10**6) for t in res.x]
    pfeas = all(sum(cc * x[j] for j, cc in d.items()) >= rhs for d, rhs in rows)
    upper = x[0] if pfeas else None
    return dict(cls=cls, s=s, contract="fullOUT" if out else "TCWM", profile_orbits=len(reps),
                variables=nv, rows=len(rows), float_opt=res.fun,
                certified_lower=str(lower), certified_upper=str(upper),
                exact=(lower is not None and lower == upper))

if __name__ == "__main__":
    cls = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    smax = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    for out in (False, True):
        for s in range(1, smax + 1):
            r = solve(cls, s, out)
            print(json.dumps(r), flush=True)
