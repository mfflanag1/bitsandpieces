#!/usr/bin/env python3
"""Exact integer checks for the finite statements of obstruction.tex.

Run: python3 -I -B check_finite.py
Standard library only. Every check is exact (integers / fractions).

1. Wheel construction (Prop. 5.1): F(n) = n/2 - 2|R(n)| >= 1 for all even n >= 516,
   via F(n+210) = F(n) + 9 and the window 516..724; then the explicit pair-free
   minimum-edit set at sampled n, rebuilt and checked.
2. Titchmarsh shift (Prop. 5.3): the inequality on random minimum-edit sets, and
   the N = 100 example where the shift exceeds 2d.
3. Eight-row certificates (Thm 7.1) at N = 142590, 143010, 148470.
4. Dyadic fibre range (Prop. 8.1): exhaustive at N = 8, 16, 32; prime profile at 2^16, 2^20.
"""
from fractions import Fraction
from itertools import combinations, product
import random


def sieve(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return s


def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def tau(n):
    r = 1
    for e in factor(n).values():
        r *= e + 1
    return r


# ---------------------------------------------------------------- 1. wheel
def wheel_F(n, isp):
    """F(n) = #ordered BB rows - #ordered RR rows = n/2 - 2|R|."""
    odd = range(1, n, 2)
    # B = odd composites divisible by 3,5 or 7; R = odd \ B
    B = set(x for x in odd if (x % 3 == 0 or x % 5 == 0 or x % 7 == 0) and not isp[x])
    Rset = set(x for x in odd if x not in B)
    bb = sum(1 for x in odd if x in B and (n - x) in B)
    rr = sum(1 for x in odd if x in Rset and (n - x) in Rset)
    assert bb - rr == n // 2 - 2 * len(Rset)
    return n // 2 - 2 * len(Rset)


def wheel_set(n, isp):
    P = [p for p in range(2, n) if isp[p]]
    B = set(x for x in range(1, n, 2) if (x % 3 == 0 or x % 5 == 0 or x % 7 == 0) and not isp[x])

    def in_S(x):  # S_n = [n/4, n/2] u (3n/4, n)
        return (4 * x >= n and 2 * x <= n) or (4 * x > 3 * n and x < n)

    dele = set(p for p in P if isp[n - p] and in_S(p))
    d = sum(1 for p in P if p <= n - p and isp[n - p])
    assert len(dele) == d
    # off-diagonal BB orbits, representative in S_n
    reps = sorted(x for x in B if (n - x) in B and x != n - x and in_S(x))
    assert len(reps) >= d, (n, len(reps), d)
    ins = reps[:d]
    Fset = (set(P) - dele) | set(ins)
    assert len(Fset) == len(P)
    assert not any((n - a) in Fset for a in Fset)  # pair-free, diagonal included
    assert len(Fset ^ set(P)) == 2 * d
    return d


def check_wheel():
    isp = sieve(30000)
    vals = {n: wheel_F(n, isp) for n in range(4, 1500, 2)}
    m = min(vals[n] for n in range(516, 725, 2))
    arg = [n for n in range(516, 725, 2) if vals[n] == m]
    for n in range(516, 1500 - 210, 2):
        assert vals[n + 210] == vals[n] + 9
    bad = [n for n in range(4, 1500, 2) if vals[n] < 1]
    print(f"[wheel] min F on 516..724 = {m} at {arg}; F(n+210)=F(n)+9 checked to 1290;"
          f" even n<1500 with F(n)<1: max = {max(bad)}")
    for n in list(range(516, 2000, 2)) + [10000, 20002, 29998]:
        wheel_set(n, isp)
    print("[wheel] explicit pair-free minimum-edit sets rebuilt and checked for even n in [516,2000) and 3 larger n")
    fails = []
    for n in range(4, 516, 2):
        try:
            wheel_set(n, isp)
        except AssertionError:
            fails.append(n)
    print(f"[wheel] below 516 the explicit construction fails exactly at {len(fails)} even n, the largest being {max(fails)}")
    return max(bad)


# ---------------------------------------------------------------- 2. Titchmarsh
def check_titchmarsh():
    rng = random.Random(1)
    isp = sieve(20000)
    worst = None
    for N in list(range(20, 400, 2)) + [1000, 5000, 10000]:
        P = [p for p in range(2, N) if isp[p]]
        pairs = [(p, N - p) for p in P if p <= N - p and isp[N - p]]
        d = len(pairs)
        base = sum(tau(N - p) for p in P)
        nonprime = [x for x in range(1, N) if not isp[x]]
        for trial in range(20):
            dele = set(rng.choice(pr) for pr in pairs)
            # insertions: non-primes x with N-x non-prime, one per orbit, not N/2 issues
            cand = [x for x in nonprime if not isp[N - x] and x < N - x]
            rng.shuffle(cand)
            if len(cand) < d:
                continue
            ins = []
            for x in cand:
                if len(ins) == d:
                    break
                ins.append(x if rng.random() < 0.5 else N - x)
            F = (set(P) - dele) | set(ins)
            assert len(F) == len(P) and not any((N - a) in F for a in F)
            I = set(ins)
            sq = sum(1 for x in I if len(factor(N - x)) == 1 and list(factor(N - x).values())[0] == 2)
            shift = sum(tau(N - a) for a in F) - base
            # h = 0, b = 0 here: inequality shift >= 2d - 3 - sq
            assert shift >= 2 * d - 3 - sq, (N, shift, d, sq)
            if N == 100 and (worst is None or shift > worst[0]):
                worst = (shift, 2 * d)
    print(f"[titchmarsh] inequality holds on all random minimum-edit sets; at N=100 max shift seen {worst[0]} vs 2d={worst[1]}")
    # exact maximum over all minimum-edit sets at N = 100 (referee item M7)
    N = 100
    d = sum(1 for p in range(2, N) if isp[p] and p <= N - p and isp[N - p])
    best = {}
    for x in range(1, N):
        if isp[x] or isp[N - x] or 2 * x == N:
            continue
        o = min(x, N - x)
        best[o] = max(best.get(o, 0), tau(N - x))
    top = sorted(best.values(), reverse=True)[:d]
    assert d == 6 and sum(top) - 2 * d == 58, (d, top)
    print(f"[titchmarsh] N=100: exact maximum shift over all minimum-edit sets = {sum(top) - 2 * d} (d={d}, taus {top})")


# ---------------------------------------------------------------- 3. eight rows
CERTS = {
    142590: dict(B=(11, 3301), leaves=(37, 41, 43), tri=(59, 61, 103)),
    143010: dict(B=(11, 3253), leaves=(37, 41, 47), tri=(59, 61, 103)),
    148470: dict(B=(11, 3389), leaves=(37, 41, 47), tri=(59, 61, 97)),
}


def isqrt(n):
    r = int(n ** 0.5)
    while r * r > n:
        r -= 1
    while (r + 1) ** 2 <= n:
        r += 1
    return r


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def check_eight():
    for N, c in CERTS.items():
        s = isqrt(N)
        hub = c['tri'][2]
        u, v = c['tri'][0], c['tri'][1]
        rows = [('B', (c['B'][0], c['B'][1]))]
        rows += [('A3', (11, l, hub)) for l in c['leaves']]
        rows += [('A3', (11, u, v)), ('A3', (11, u, hub)), ('A3', (11, v, hub))]
        rows += [('H', tuple(c['leaves']))]
        small_divs = {}
        for cls, fac in rows:
            t = 1
            for q in fac:
                assert is_prime(q)
                t *= q
            p = N - t
            assert is_prime(p) and 2 * p >= N and 4 * p <= 3 * N, (N, fac)
            assert len(set(fac)) == len(fac)
            divs = [e for e in range(2, s + 1) if t % e == 0]
            small_divs[fac] = divs
            # the only divisors <= sqrt N are 1 and the displayed prime factors below sqrt N
            assert divs == sorted(q for q in fac if q <= s), (N, fac, divs)
        # dual identity: c1 = Z_H - sum_i Z_{i,hub} + 3/2 (Z_B + Z_{u,hub} + Z_{v,hub} - Z_{u,v})
        # check as a formal identity in the variables c_q (linear map)
        primes = sorted(set(q for _, f in rows for q in f if q <= s))

        def K(fac, cvec):
            return cvec[1] + sum(cvec[q] for q in fac if q <= s)

        def comb(cvec):
            ZB = K(rows[0][1], cvec)
            Zl = [K((11, l, hub), cvec) for l in c['leaves']]
            Zuv, Zuh, Zvh = K((11, u, v), cvec), K((11, u, hub), cvec), K((11, v, hub), cvec)
            ZH = K(tuple(c['leaves']), cvec)
            return ZH - sum(Zl) + Fraction(3, 2) * (ZB + Zuh + Zvh - Zuv), \
                [ZB] + Zl + [Zuv, Zuh, Zvh, ZH]

        rng = random.Random(7)
        for _ in range(200):
            cvec = {1: Fraction(rng.randint(-50, 50), rng.randint(1, 9))}
            for q in primes:
                cvec[q] = Fraction(rng.randint(-50, 50), rng.randint(1, 9))
            val, _ = comb(cvec)
            assert val == cvec[1]
        # sum of |coefficients| = 1 + 3 + 4*(3/2) = 10
        # equality case
        L1, L2, L3 = c['leaves']
        eq = {1: Fraction(1), c['B'][0]: Fraction(-9, 10), hub: Fraction(1, 10), u: Fraction(-1, 10),
              v: Fraction(-1, 10), L1: Fraction(-3, 10), L2: Fraction(-3, 10), L3: Fraction(-3, 10)}
        for q in primes:
            eq.setdefault(q, Fraction(0))
        _, Z = comb(eq)
        assert max(abs(z) for z in Z) == Fraction(1, 10), (N, Z)
        print(f"[eight-row] N={N}: rows prime-anchored in [N/2,3N/4], small divisors as displayed,"
              f" dual identity exact, equality case max|K| = 1/10")


# ---------------------------------------------------------------- 4. dyadic fibres
def fibre_range(N, Pset):
    H = N // 2
    Lo = Up = 0
    for r in range(1, H // 2, 2):
        s = H - r
        fr = (r in Pset) + ((r + H) in Pset)
        fs = (s in Pset) + ((s + H) in Pset)
        Lo += max(0, fr + fs - 2)
        Up += min(fr, fs)
    return Lo, Up


def pairs(N, S):
    return sum(1 for a in S if a <= N - a and (N - a) in S)


def check_dyadic():
    for k in (3, 4, 5):
        N = 2 ** k
        H = N // 2
        odds = list(range(1, N, 2))
        seen = {}
        for mask in range(1 << len(odds)):
            S = frozenset(o for i, o in enumerate(odds) if mask >> i & 1)
            prof = tuple(((r in S) + ((r + H) in S)) for r in range(1, H, 2))
            seen.setdefault(prof, set()).add(pairs(N, S))
        for prof, cnts in seen.items():
            S0 = set()
            for i, r in enumerate(range(1, H, 2)):
                f = prof[i]
                if f >= 1:
                    S0.add(r)
                if f == 2:
                    S0.add(r + H)
            Lo, Up = fibre_range(N, S0)
            assert cnts == set(range(Lo, Up + 1)), (N, prof, cnts, Lo, Up)
        print(f"[dyadic] N={N}: all {1 << len(odds)} odd subsets; attainable pair counts = [L,U] for every profile")
    isp = sieve(2 ** 20)
    for k in (16, 20):
        N = 2 ** k
        Pset = set(p for p in range(3, N, 2) if isp[p])
        Lo, Up = fibre_range(N, Pset)
        print(f"[dyadic] N=2^{k}: prime profile [L,U] = [{Lo},{Up}], actual unordered pairs = {pairs(N, Pset)}")


if __name__ == "__main__":
    check_wheel()
    check_titchmarsh()
    check_eight()
    check_dyadic()
    print("ALL CHECKS PASSED")
