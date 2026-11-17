"""Margin 2: self-tests of the independent engine (m2_engine.py, m2_loss.py).

 T1  exact identities of the truncated-power algebra, in rational arithmetic:
       (a) the density of x_1+..+x_k vanishes identically beyond the sum of right endpoints;
       (b) its total mass is the product of the bin masses.
 T2  the binomial formula for W_c against brute-force enumeration of position subsets.
 T3  sieve Taylor models against closed forms: fbar = log(s-1) on [2,4] (interval test) and
     Fbar(5), fbar(6) against mpmath quadrature of the delay equations (float comparison).
 T4  box integrals and densities against mpmath quadrature (float comparison, non-rigorous).
Usage: python3 -I -B m2_selftest.py <weights.txt>
"""
import itertools
import pathlib
import random
import sys
from collections import Counter
from fractions import Fraction
from math import factorial

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))   # -I drops the script dir
import m2_engine as E
import m2_loss as Lm
from mpmath import iv, mp, mpf, quad, log

WPATH = sys.argv[1]
ok = True


def check(name, cond, extra=''):
    global ok
    ok = ok and bool(cond)
    print(('PASS ' if cond else 'FAIL ') + name, extra)


# ------------------------------------------------------------------ T1
def exact_groups(bins, n1s, open_top):
    groups, den = {0: [1]}, 1
    masses = Fraction(1)
    for b in bins:
        L, R = E.bin_ends(b, open_top)
        n1 = n1s[b]
        C, hw, AL, AR = E.bin_poly(L, R, n1)
        groups = E.append_bin(groups, L, R, AL, AR)
        den *= C**n1
        m = Fraction(0)
        for i in range(n1):
            m += Fraction((-1)**i*((R - C)**(i + 1) - (L - C)**(i + 1)), (i + 1)*C**(i + 1))
        masses *= m
    return groups, den, masses


n1s = {b: 6 for b in range(16)}
n1s[15] = 8
for bins in [(0,), (0, 0), (0, 3, 7), (1, 1, 1, 4), (0, 0, 0, 0, 2, 5), (0, 15), (2, 2, 15), (0, 0, 0, 0, 0, 0, 1, 1)]:
    open_top = 15 in bins
    groups, den, masses = exact_groups(bins, n1s, open_top)
    xmax = sum(E.bin_ends(b, open_top)[1] for b in bins)
    zero = all(sum(Fraction(P[N]*(X - g)**(N - 1), factorial(N - 1))
                   for g, P in groups.items() for N in range(1, len(P))) == 0
               for X in (xmax, xmax + 7, xmax + 1001))
    mass = sum(Fraction(P[N]*(xmax - g)**N, factorial(N)) for g, P in groups.items() for N in range(1, len(P)))
    check('T1 exact vanishing beyond support and exact mass, bins %s' % (bins,),
          zero and mass == masses*den)

# ------------------------------------------------------------------ T2
Lm.setup(WPATH, 9)
weights = E.read_weights(WPATH)
rng = random.Random(20261125)
bad = 0
for _ in range(3000):
    k = rng.randint(1, 9)
    bins = tuple(sorted(rng.choice(range(16)) if rng.random() < .3 else rng.choice(range(6)) for _ in range(k)))
    brute = 100000
    for size in range(1, 5):
        for pos in itertools.combinations(range(k), size):
            brute -= weights.get(tuple(bins[i] for i in pos), 0)
    if brute != Lm.weight_units(Counter(bins)):
        bad += 1
check('T2 W_c binomial formula equals brute-force subset sum on 3000 random multisets', bad == 0)

# ------------------------------------------------------------------ T3
tab = E.SieveTables(D=14)
inside = True
for n in range(64, 128):
    s = iv.mpf(n + 1)/32
    v, ex = tab.value_right('f', n), iv.log(s - 1)
    inside = inside and v.a <= ex.b and ex.a <= v.b and v.delta.b < mpf(10)**-24
check('T3 fbar enclosures meet log(s-1) at the 64 grid points of (2,4], widths < 1e-24', inside)
mp.dps = 30
F5 = 1 + quad(lambda v: log(v - 2)/(v - 1), [3, 4, 5])
check('T3 Fbar(5) vs quadrature', abs(mpf(tab.value_right('F', 159).mid) - F5) < mpf(10)**-20, str(F5))


def Fb(v):
    return 1 if v <= 3 else 1 + quad(lambda w: log(w - 2)/(w - 1), [3, v])


f6 = log(3) + quad(lambda s: Fb(s - 1)/(s - 1), [4, 5, 6])
check('T3 fbar(6) vs nested quadrature', abs(mpf(tab.value_right('f', 191).mid) - f6) < mpf(10)**-15, str(f6))
check('T3 Fbar, fbar nondecreasing and Fbar >= fbar >= 0 on the grid',
      all(tab.value_right('F', n).a >= tab.value_right('F', n - 1).a - mpf(10)**-20 and
          tab.value_right('f', n).a >= tab.value_right('f', n - 1).a - mpf(10)**-20 and
          tab.value_right('F', n).a >= tab.value_right('f', n).b >= 0 for n in range(1, 400)))


# ------------------------------------------------------------------ T4
def tm_float(T, xi):
    return sum(mpf(c.mid)*xi**i for i, c in enumerate(T.c))


def G_float(which, s):
    n = min(int(s*32), 399)
    return tm_float((tab.F if which == 'F' else tab.f)[n], (s - mpf(2*n + 1)/64)*64)


n12 = {b: E.choose_n1(*E.bin_ends(b), 12) for b in range(16)}
mp.dps = 20
for bins, which in [((0,), 'F'), ((13,), 'F'), ((0, 3), 'f'), ((5, 5), 'f')]:
    lo, hi, _ = E.box_integral(bins, n12, which, tab)
    ends = [(mpf(E.bin_ends(b)[0])/1600, mpf(E.bin_ends(b)[1])/1600) for b in bins]
    if len(bins) == 1:
        ex = quad(lambda x: G_float(which, 25*(mpf(1)/2 - x))/(1 - 2*x)/x, list(ends[0]))
    else:
        def bps(lo_, hi_, x):
            pts = [lo_] + [mpf(1)/2 - mpf(n)/800 - x for n in range(400) if lo_ < mpf(1)/2 - mpf(n)/800 - x < hi_] + [hi_]
            return sorted(pts)
        xb = sorted(set([ends[0][0], ends[0][1]] + [mpf(1)/2 - mpf(n)/800 - yy for n in range(400) for yy in ends[1] if ends[0][0] < mpf(1)/2 - mpf(n)/800 - yy < ends[0][1]]))
        ex = quad(lambda x: quad(lambda y: G_float(which, 25*(mpf(1)/2 - x - y))/(1 - 2*x - 2*y)/(x*y),
                                 bps(ends[1][0], ends[1][1], x)), xb)
    check('T4 box %s %s vs quadrature' % (bins, which), abs(mpf(lo.mid) - ex) < mpf(10)**-9*ex,
          '[%s, %s] quad %s' % (mp.nstr(mpf(lo.mid), 15), mp.nstr(mpf(hi.mid), 15), mp.nstr(ex, 15)))


def rho3(c):
    (l1, r1), (l2, r2), (l3, r3) = [(mpf(E.bin_ends(b, True)[0])/1600, mpf(E.bin_ends(b, True)[1])/1600) for b in c]

    def inner(x1):
        a, b = max(l2, 1 - x1 - r3), min(r2, 1 - x1 - l3)
        if b <= a:
            return mpf(0)
        cc = 1 - x1
        return (log(b/(cc - b)) - log(a/(cc - a)))/cc/x1
    pts = sorted(set([l1, r1] + [p for p in (1 - l2 - r3, 1 - l2 - l3, 1 - r2 - r3, 1 - r2 - l3) if l1 < p < r1]))
    return quad(inner, pts)


for c in [(0, 5, 15), (0, 0, 15), (0, 15, 15), (2, 12, 14)]:
    groups, den = {0: [1]}, 1
    for b in c:
        L, R, AL, AR, d, cd, n1 = Lm._G['bins'][b]
        groups = E.append_bin(groups, L, R, AL, AR, cutoff=E.TOP)
        den *= d
    num, jf = Lm.density_at_top(groups)
    mine = mpf(num*E.TOP)/mpf(jf*den)
    ex = rho3(c)
    check('T4 three-factor density at sum 1, bins %s' % (c,), abs(mine - ex) <= mpf(10)**-8*max(ex, mpf(10)**-30),
          '%s vs %s' % (mp.nstr(mine, 12), mp.nstr(ex, 12)))

print('ALL SELF-TESTS PASSED' if ok else 'SELF-TEST FAILURE')
sys.exit(0 if ok else 1)
