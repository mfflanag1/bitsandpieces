"""2026-11-14 step 1: exact check of the padding theorem (PADDING_PROOF.md) for n = 4..8.
Extends ../session_2026-11-13/step1_recheck.py part (b). For every n it checks, in
Fraction arithmetic (HiGHS only locates vertices / dual supports):
  * base game v: totally balanced, exact, core box [0,1]^4 x {0}^Z, and the closed-form
    core points (a,a,1-a,1-a,0..) at a = 0, 1/2, 1 are core points;
  * each raised game w_l (triple [4]-{l} plus all nulls raised from 1 to 2): totally
    balanced, not exact, unique core point equal to the predicted p_l;
  * caps and the contradiction sum caps = 0 < 2 = v(N);
  * the three-game subfamily {v, w_2, w_4}: no compatible selection (exact LP Farkas
    certificate, re-verified exactly);
  * remark: raising the triple alone (without nulls) leaves the subgame on T u Z with an
    empty core for n >= 5 (exact balanced-collection certificate).
"""
import sys, json
from fractions import Fraction as F
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exact_tools import masks, members, sub_masks, core_lp, verify_core_point, certified_min, unit, indicator

def mname(m, n): return ''.join(str(p + 1) for p in members(m, n))

def h(s):
    s &= 0b1111; k = bin(s).count('1')
    if k <= 1: return F(0)
    if k == 2: return F(0) if s in (0b0011, 0b1100) else F(1)
    return F(1) if k == 3 else F(2)

def tb(v, n):
    for T in masks(n):
        st, x, _ = core_lp(v, n, T, [F(0)] * n)
        if st != 0 or x is None or not verify_core_point(v, n, T, x): return False
    return True

def exact(v, n):
    N = (1 << n) - 1
    for S in masks(n):
        if S == N: continue
        r = certified_min(v, n, N, indicator(n, S)); assert r is not None
        if r[0] > v[S]: return False, mname(S, n)
    return True, None

def box(v, n):
    N = (1 << n) - 1; out = []
    for i in range(n):
        lo = certified_min(v, n, N, unit(n, i)); hi = certified_min(v, n, N, unit(n, i, -1))
        assert lo and hi; out.append((lo[0], -hi[0]))
    return out

def sub_core_empty_cert(v, n, U):
    """exact: y_S >= 0 on proper submasks of U with sum y 1_S = 1_U and sum y v(S) > v(U)."""
    # found via LP min over core of subgame of 0 is infeasible; build certificate from LP
    import numpy as np
    from scipy.optimize import linprog
    from exact_tools import _exact_solve
    P = [S for S in sub_masks(U) if S != U]; pl = members(U, n)
    A = np.array([[1.0 if S >> p & 1 else 0.0 for S in P] for p in pl])
    r = linprog([-float(v[S]) for S in P], A_eq=A, b_eq=np.ones(len(pl)), bounds=[(0, None)] * len(P), method='highs')
    supp = [k for k in range(len(P)) if r.x[k] > 1e-9]
    y = _exact_solve([[F(1) if P[k] >> p & 1 else F(0) for k in supp] for p in pl], [F(1)] * len(pl), len(supp))
    if y is None or any(t < 0 for t in y): return None
    tot = sum(t * v[P[k]] for t, k in zip(y, supp))
    return ({mname(P[k], n): str(t) for t, k in zip(y, supp)}, str(tot)) if tot > v[U] else None

OUT = {}
for n in range(4, 9):
    N = (1 << n) - 1; Z = sum(1 << p for p in range(4, n))
    v = {S: h(S) for S in masks(n)}
    rec = {}
    rec['base_TB'] = tb(v, n); rec['base_exact'] = exact(v, n)[0]
    bx = box(v, n)
    rec['base_box_ok'] = bx == [(F(0), F(1))] * 4 + [(F(0), F(0))] * (n - 4)
    rec['segment_points_in_core'] = all(verify_core_point(v, n, N, [a, a, 1 - a, 1 - a] + [F(0)] * (n - 4)) for a in (F(0), F(1, 2), F(1)))
    pred = {0: [0, 0, 1, 1], 1: [0, 0, 1, 1], 2: [1, 1, 0, 0], 3: [1, 1, 0, 0]}  # l (0-based) -> p_l
    caps = [None] * n; ws = {}
    for l in range(4):
        R = (0b1111 & ~(1 << l)) | Z
        w = dict(v); assert w[R] == 1; w[R] = F(2); ws[l] = (R, w)
        b = box(w, n); uniq = all(a == c for a, c in b)
        pt = [a for a, _ in b]
        r = {'R': mname(R, n), 'TB': tb(w, n), 'exact': exact(w, n)[0], 'unique': uniq,
             'point_ok': pt == [F(t) for t in pred[l]] + [F(0)] * (n - 4)}
        rec[f'raise_drop{l+1}'] = r
        for p in members(R, n): caps[p] = pt[p] if caps[p] is None else min(caps[p], pt[p])
    rec['caps'] = [str(c) for c in caps]
    rec['contradiction'] = all(c is not None for c in caps) and sum(caps) < v[N]
    # three-game subfamily {v, w_drop2, w_drop4}: sigma_1(v)=a <= sigma_1(w_drop2)=0 (1 in R_drop2),
    # sigma_3(v)=1-a <= sigma_3(w_drop4)=0 (3 in R_drop4). Exact Farkas: core(v) row combination
    # x1 + x3 >= v(13) = 1 together with x1 <= 0, x3 <= 0 -> 0 >= 1.
    R2, w2 = ws[1]; R4, w4 = ws[3]
    rec['three_game'] = bool(R2 >> 0 & 1 and R4 >> 2 & 1 and box(w2, n)[0] == (0, 0) and box(w4, n)[2] == (0, 0)
                             and v[0b0101] == 1)
    # remark: raising the triple alone
    if n >= 5:
        T = 0b1101; w = dict(v); w[T] = F(2)
        cert = sub_core_empty_cert(w, n, T | Z)
        rec['raise_triple_only_subgame_TuZ_empty'] = cert
    print(n, json.dumps({k: (val if not isinstance(val, F) else str(val)) for k, val in rec.items()}, default=str), flush=True)
    OUT[n] = rec
json.dump(OUT, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'padding_check.json'), 'w'), indent=1, default=str)
