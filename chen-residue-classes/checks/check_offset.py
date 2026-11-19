"""Classical localized Chen coefficient and an independently inverted shift census."""

from array import array
from collections import Counter
from fractions import Fraction as Q
from math import ceil, floor, gcd, isqrt
from pathlib import Path
from runpy import run_path


def check_coefficient():
    helper = run_path(str(Path(__file__).resolve().parent / 'weighted_check.py'))
    lo, hi = helper['sieve'](10000)
    theta, a, b = Q(495, 1000), Q(108, 1000), Q(1, 3)
    ticks = helper['TICKS']
    base = 2*Q(lo[floor(10000*theta/a)], ticks)/theta
    mark = helper['integrate'](
        lambda l, r: Q(hi[ceil(10000*(theta-l)/a)], ticks)/(l*(theta-r)),
        a, b, -1)
    triple = helper['integrate'](
        lambda l, r: helper['logs']((1-l-b)/b)[1]/(l*(1-l)), a, b, -1)/theta
    bad = 2*helper['logs'](Q(51, 49))[1]/theta
    net = base-mark-triple-bad
    assert net > Q(37, 1000)
    print('outward coefficient bounds, millionths:', floor(10**6*base),
          ceil(10**6*mark), ceil(10**6*triple), ceil(10**6*bad),
          floor(10**6*net))


def census():
    n = 2**23
    lo, hi = n//4, n//2
    # For primary sums and complementary factorizations use independent
    # routes below. The least-factor sieve covers all reflected shift values.
    spf = array('I', [0])*(n+1)
    for i in range(2, isqrt(n)+1):
        if not spf[i]:
            for j in range(i*i, n+1, i):
                if not spf[j]:
                    spf[j] = i
    def prime(k):
        return k >= 2 and spf[k] == 0
    def rough_chen(k):
        if prime(k):
            return True
        r = spf[k]
        s = k//r
        return r != s and prime(s) and r**250 > n**27 and s**100 > n**51

    sources = []
    # Forward generation by ordering the two prime factors.
    for r in range(11, isqrt(n)+1):
        if not prime(r) or r**250 <= n**27:
            continue
        for s in range(max(r+1, n//(2*r)+1), 3*n//(4*r)+1):
            if prime(s) and s**100 > n**51:
                p = n-r*s
                if prime(p) and gcd(p*s*r, 210) == 1:
                    sources.append((p, r, s))
    print('central admissible sources:', len(sources))
    for j in range(1, 9):
        forward = Counter()
        real_pairs = set()
        for p, r, s in sources:
            x = p + 210*(r-1+j)
            if lo <= x < hi and prime(x) and rough_chen(n-x):
                assert gcd(x*(n-x), 210) == 1
                forward[x] += 1
                if prime(n-x):
                    real_pairs.add(x)
        inverse = Counter()
        # Recover all original rows from one output and the announced index.
        for x in range(lo+1, hi, 2):
            if not prime(x) or not rough_chen(n-x) or gcd(x*(n-x), 210) != 1:
                continue
            z = n-x+210*(j-1)
            v = z
            while v > 1:
                r = spf[v] or v
                while v % r == 0:
                    v //= r
                if r <= 7 or r**250 <= n**27:
                    continue
                s = z//r+210
                p = x-210*(r-1+j)
                if (r < s and s**100 > n**51 and lo <= p < hi
                        and prime(p) and prime(s)):
                    assert p+r*s == n
                    inverse[x] += 1
        assert inverse == forward and max(forward.values()) <= 9
        print('j, edges, distinct outputs, prime pairs, prime-semiprimes:',
              j, sum(forward.values()), len(forward), len(real_pairs),
              len(forward)-len(real_pairs))


if __name__ == '__main__':
    check_coefficient()
    census()
