"""Margin 2: independent enclosure of the switched-loss constant I (LOSS.md).

    I = sum_{k=3}^{24} (1/k!) INT_{x_i >= 1/25, sum x_i = 1} [W(x)]_+ / (x_1...x_k) dx_1..dx_{k-1}

Own derivation.  Group the ordered tuples by the sorted multiset c of their bins (bins
0..14 = [(32+23b)/800, (55+23b)/800), bin 15 = [377/800, 1]).  W is constant on a multiset:

    W_c = 1 - sum_{table rows e} w_e * prod_b binom(c_b, e_b)      (c_b, e_b = multiplicities),

because the number of position subsets of c whose bins form the multiset e is that product.
The k!/prod c_b! orderings of c contribute equally, so

    I = sum_c [W_c]_+ / (prod_b c_b!) * rho_c(1),

rho_c = density at 1 of x_1+...+x_k for independent x_i with densities 1/x on their bins.
rho_c(1) is evaluated EXACTLY (integers) for the polynomial bin densities of m2_engine.py and
then bracketed:  rho_poly(1) <= rho_c(1) <= rho_poly(1) / prod_i (1 - eta_i^n1_i).
(The engine works in X = 1600 x, where the density of the sum is 1/1600 of rho_c; the factor
1600 is restored in walk().)
All rounding is by integer floor/ceil at scale 10^-30, once per multiset.

Usage: python3 -I -B m2_loss.py <weights.txt> <out json> [tol_exp=9] [workers=4]
"""
import json
import pathlib
import sys
import time
from collections import Counter
from math import comb, factorial
from multiprocessing import Pool

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))   # -I drops the script dir
import m2_engine as E

SCALE = 10**30
WUNIT = 100000
KMAX = 25

_G = {}


def setup(weights_path, tol_exp):
    weights = E.read_weights(weights_path)
    assert all(0 <= b <= 13 for key in weights for b in key)
    rows = [(Counter(key), w) for key, w in weights.items()]
    data = []
    for b in range(16):
        L, R = E.bin_ends(b, open_top=True)
        n1 = E.choose_n1(L, R, tol_exp)
        C, hw, AL, AR = E.bin_poly(L, R, n1)
        data.append((L, R, AL, AR, C**n1, C**n1 - hw**n1, n1))
    _G['rows'] = rows
    _G['bins'] = data


def weight_units(counts):
    """W_c in units of 1e-5 (exact integer)."""
    tot = WUNIT
    for e, w in _G['rows']:
        ways = 1
        for b, m in e.items():
            have = counts.get(b, 0)
            if have < m:
                ways = 0
                break
            ways *= comb(have, m)
        tot -= w*ways
    return tot


def density_at_top(groups):
    """(Num, Jf): sum_g sum_N G_g[N] (1600-g)^(N-1)/(N-1)!  =  Num / Jf  exactly."""
    J = max(len(P) for P in groups.values()) - 2
    ff = [1]*(J + 1)
    for j in range(J - 1, -1, -1):
        ff[j] = ff[j + 1]*(j + 1)                 # J!/j!
    num = 0
    for g, P in groups.items():
        tau = E.TOP - g
        if tau <= 0:
            continue
        acc = 0
        for j in range(len(P) - 2, -1, -1):       # a_j = P[j+1]
            acc = P[j + 1]*ff[j] + tau*acc
        num += acc
    return num, ff[0]


def walk(bins, groups, den, cden, minshift, acc):
    acc['visited'] += 1
    k = len(bins)
    if k >= 3:
        W = weight_units(Counter(bins))
        if W > 0:
            acc['positive_weight'] += 1
            if groups:
                num, jf = density_at_top(groups)
                if num < 0:
                    raise ArithmeticError('negative density for %s' % (bins,))
                if num > 0:
                    acc['contributing'] += 1
                    sym = 1
                    for c in Counter(bins).values():
                        sym *= factorial(c)
                    # density in x-units = 1600 * density in X-units (X = 1600 x)
                    top = W*num*SCALE*E.TOP
                    acc['lo'][k] += top // (WUNIT*sym*jf*den)
                    acc['hi'][k] += -((-top) // (WUNIT*sym*jf*cden))
                    acc['wmax'][k] = max(acc['wmax'][k], W)
    for b in range(bins[-1] if bins else 0, 16):
        L, R, AL, AR, d, cd, n1 = _G['bins'][b]
        if minshift + L >= E.TOP:
            break
        if k + 1 > KMAX:
            raise ArithmeticError('more than 25 factors')
        new = E.append_bin(groups, L, R, AL, AR, cutoff=E.TOP)
        walk(bins + (b,), new, den*d, cden*cd, minshift + L, acc)


def fresh():
    return {'visited': 0, 'positive_weight': 0, 'contributing': 0,
            'lo': [0]*(KMAX + 2), 'hi': [0]*(KMAX + 2), 'wmax': [0]*(KMAX + 2)}


def run_prefix(args):
    weights_path, tol_exp, prefix = args
    if not _G:
        setup(weights_path, tol_exp)
    groups, den, cden, minshift = {0: [1]}, 1, 1, 0
    for b in prefix:
        L, R, AL, AR, d, cd, n1 = _G['bins'][b]
        groups = E.append_bin(groups, L, R, AL, AR, cutoff=E.TOP)
        den *= d
        cden *= cd
        minshift += L
    acc = fresh()
    walk(prefix, groups, den, cden, minshift, acc)
    return prefix, acc


def main():
    weights_path, out_path = sys.argv[1], sys.argv[2]
    tol_exp = int(sys.argv[3]) if len(sys.argv) > 3 else 9
    workers = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    setup(weights_path, tol_exp)
    t0 = time.time()
    # root and the single-bin nodes are counted here; subtrees are split at depth 2
    total = fresh()
    total['visited'] += 1
    tasks = []
    for b0 in range(16):
        L0 = _G['bins'][b0][0]
        if L0 >= E.TOP:
            break
        total['visited'] += 1
        for b1 in range(b0, 16):
            if L0 + _G['bins'][b1][0] >= E.TOP:
                break
            tasks.append((weights_path, tol_exp, (b0, b1)))
    with Pool(workers) as pool:
        for prefix, acc in pool.imap_unordered(run_prefix, tasks):
            for key in ('visited', 'positive_weight', 'contributing'):
                total[key] += acc[key]
            for k in range(KMAX + 2):
                total['lo'][k] += acc['lo'][k]
                total['hi'][k] += acc['hi'][k]
                total['wmax'][k] = max(total['wmax'][k], acc['wmax'][k])
    lo, hi = sum(total['lo']), sum(total['hi'])

    def show(n, up):
        if up:
            n = -((-n) // 10**12)
        else:
            n //= 10**12
        return f'{n // 10**18}.{n % 10**18:018d}'
    print('terms per bin density n1:', [d[6] for d in _G['bins']], ' tol 1e-%d' % tol_exp)
    print('sorted multisets visited (incl. empty):', total['visited'])
    print('multisets with k>=3 and W>0:', total['positive_weight'],
          '; of these with positive density at sum 1:', total['contributing'])
    print('k   I_k lower             I_k upper             max W (1e-5 units)')
    for k in range(3, KMAX + 1):
        print(f'{k:2d}  {show(total["lo"][k], False)}  {show(total["hi"][k], True)}  {total["wmax"][k]}')
    print('I in [%s, %s]' % (show(lo, False), show(hi, True)))
    print('seconds', round(time.time() - t0, 1))
    json.dump({'I_lo': show(lo, False), 'I_hi': show(hi, True), 'tol_exp': tol_exp,
               'n1': [d[6] for d in _G['bins']],
               'visited': total['visited'], 'positive_weight': total['positive_weight'],
               'contributing': total['contributing'],
               'by_k': {str(k): [show(total['lo'][k], False), show(total['hi'][k], True)]
                        for k in range(3, KMAX + 1)}}, open(out_path, 'w'), indent=0)


if __name__ == '__main__':
    main()
