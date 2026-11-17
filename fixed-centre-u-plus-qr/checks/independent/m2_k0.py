"""Margin 2: independent enclosure of the direct coefficient K0 (DIRECT.md).

    K0 = fbar(d/a) - sum_{w>0} w C_B(Fbar) + sum_{w<0} (-w) C_B(fbar),
    C_B(G) = (prod_j c_j!)^-1 INT_B G((d-t)/a)/(1-t/d) prod dx_i/x_i,   a = 1/25, d = 1/2.

Usage: python3 -I -B m2_k0.py <path to weights.txt> <output json>
Only the frozen weight table is read.  All arithmetic: exact integers for the sum densities,
mpmath.iv (outward rounding, 160 bits) for the kernels; see m2_engine.py.
"""
import json
import pathlib
import sys
import time
from collections import Counter
from fractions import Fraction
from math import factorial, floor, ceil

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))   # -I drops the script dir
import m2_engine as E
from mpmath import iv

TOL_EXP = 12          # bin densities: eta^n1 <= 1e-12


def dec(x, places=24, up=False):
    """Exact directed decimal string of an mpmath.iv endpoint (point interval)."""
    fr = E.lo_frac(x) if not up else E.hi_frac(x)
    v = fr*10**places
    n = ceil(v) if up else floor(v)
    sign = '-' if n < 0 else ''
    n = abs(n)
    return f'{sign}{n // 10**places}.{n % 10**places:0{places}d}'


def main():
    weights = E.read_weights(sys.argv[1])
    out_path = sys.argv[2]
    t0 = time.time()
    # ---- table sanity (own version of the checks described in DIRECT.md)
    assert Counter(len(k) for k in weights) == {1: 14, 2: 37, 3: 53, 4: 28}
    assert all(0 <= b < 16 for k in weights for b in k)
    worst = min(E.HALF - sum(E.bin_ends(b)[1] for b in k) for k in weights)
    assert worst > 0
    print('weights: 132 rows; least distance of a box from the level d, in doubled ticks:', worst,
          '(= s >= %s)' % Fraction(worst, 64))
    # W <= 1 on rows with at most two prime factors (bin 16 = everything above the bins)
    bad = []
    for i in range(17):
        wi = weights.get((i,), 0)
        if wi < 0:
            bad.append((i,))
        for j in range(i, 17):
            if wi + weights.get((j,), 0) + weights.get((i, j), 0) < 0:
                bad.append((i, j))
    print('W <= 1 on one- and two-factor rows (153 bin pairs incl. the unmarked range):',
          'OK' if not bad else 'FAILS at %s' % bad)
    # ---- sieve functions
    tab = E.SieveTables(D=14)
    base = tab.value_right('f', 399)
    print('fbar(12.5) in [%s, %s]' % (dec(base.a), dec(base.b, up=True)))
    n1s = {b: E.choose_n1(*E.bin_ends(b), TOL_EXP) for b in range(16)}
    print('terms per bin density n1:', n1s)
    K0 = base
    rows = []
    pos_sum = iv.mpf(0)
    neg_sum = iv.mpf(0)
    for bins, w in weights.items():
        which = 'F' if w > 0 else 'f'
        lo, hi, _ = E.box_integral(bins, n1s, which, tab)
        sym = 1
        for c in Counter(bins).values():
            sym *= factorial(c)
        C = iv.mpf([lo.a, hi.b])/sym
        term = iv.mpf(w)/100000*C
        K0 = K0 - term
        if w > 0:
            pos_sum += term
        else:
            neg_sum += -term
        rows.append({'bins': list(bins), 'weight': w, 'kernel': which,
                     'C_lo': dec(C.a), 'C_hi': dec(C.b, up=True)})
    print('sum_{w>0} w C_B(Fbar) in [%s, %s]' % (dec(pos_sum.a), dec(pos_sum.b, up=True)))
    print('sum_{w<0} |w| C_B(fbar) in [%s, %s]' % (dec(neg_sum.a), dec(neg_sum.b, up=True)))
    print('K0 in [%s, %s]' % (dec(K0.a), dec(K0.b, up=True)))
    print('width', dec((K0.b - K0.a).b, 30, up=True), ' seconds', round(time.time() - t0, 1))
    grid = {'F': [], 'f': []}
    for n in range(400):
        for which in ('F', 'f'):
            v = tab.value_right(which, n)
            grid[which].append([dec(v.a), dec(v.b, up=True)])
    json.dump({'K0_lo': dec(K0.a), 'K0_hi': dec(K0.b, up=True),
               'fbar_12_5': [dec(base.a), dec(base.b, up=True)],
               'n1': n1s, 'tol_exp': TOL_EXP, 'prec_bits': iv.prec, 'taylor_degree': tab.D,
               'boxes': rows, 'grid_right_endpoints_s=(n+1)/32': grid}, open(out_path, 'w'), indent=0)


if __name__ == '__main__':
    main()
