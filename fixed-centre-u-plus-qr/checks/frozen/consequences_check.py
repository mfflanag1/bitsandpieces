"""Rational checks for the improved cutoff and the frozen weight's semiprime bill."""

from fractions import Fraction as F
from math import gcd, isqrt
from pathlib import Path


def check_margins():
    rows = [line.split() for line in Path(__file__).with_name("weights.txt").read_text().splitlines()]
    singles = {int(row[1]): F(int(row[2]), 100000) for row in rows if row[0] == "1"}
    assert 1 - singles[0] == F(16705, 100000)
    direct_low = F(169436740306, 10**12)
    direct_high = F(175340168998, 10**12)
    loss_high = F(79151623, 10**9)
    margin = direct_low - 2 * loss_high
    strip = 2 * (1 - singles[0]) * F(1, 1000) / (F(1, 25) * F(24, 25))
    assert margin - strip == F(3649460209, 1500000000000)
    assert F(9, 20) * (margin - strip) > F(1, 1000)
    assert direct_low - F(133, 66) * (loss_high + strip / 2) > F(11, 10000)
    assert direct_low - F(33, 16) * loss_high > F(61, 10000)
    lower = F(0)
    for j in range(16):
        left = F(32 + 23 * j, 800)
        right = F(32 + 23 * (j + 1), 800)
        lower += (right - left) * (1 - singles.get(j, 0)) / (right * (1 - right))
    assert lower > F(13685, 10000)
    assert 4 * direct_high / lower < F(513, 1000)
    print("Baseline margin, strip charge, final count coefficient", margin, strip, F(9, 20) * (margin-strip))
    print("Semiprime mass > 1.3685; break-even upper coefficient < 0.513")


def prime_factors(n):
    factors = []
    k = 2
    while k * k <= n:
        while n % k == 0:
            factors.append(k)
            n //= k
        k += 1
    if n > 1:
        factors.append(n)
    return factors


def map_rows(n):
    # Determine membership in both prime intervals by cubing exact inequalities.
    qs = [q for q in range(2, isqrt(n) + 1)
          if 125 * n <= 64*q**3 and 8*q**3 <= 27*n and prime_factors(q) == [q]]
    xmax = isqrt(n) + 1
    while 8*xmax**3 <= n*n:
        xmax *= 2
    rs = [r for r in range(2, xmax + 1)
          if 8*n*n <= 125*r**3 and 8*r**3 <= n*n and prime_factors(r) == [r]]
    rows = []
    for q in qs:
        for r in rs:
            u = n - q*r
            factors = prime_factors(u)
            if gcd(u, n) != 1 or len(factors) not in (1, 2) or len(set(factors)) != len(factors):
                continue
            if factors[0]**1000 > n**41:
                rows.append((q, r, *factors))
    return rows


def check_controls():
    for n in (65536, 1000000):
        rows = map_rows(n)
        assert len({q*r for q,r,*_ in rows}) == len(rows)
        assert all(len(set(row)) == len(row) for row in rows)
        used = set()
        matching = []
        for row in rows:
            if set(row).isdisjoint(used):
                used.update(row)
                matching.append(row)
        prime_rows = sum(len(row) == 3 for row in rows)
        expected = {65536: (7, 12, 2), 1000000: (81, 203, 5)}
        assert (prime_rows, len(rows) - prime_rows, len(matching)) == expected[n]
        for q, r, *factors in matching:
            u = factors[0] if len(factors) == 1 else factors[0]*factors[1]
            assert q*r + u == n
        print("Centre, prime rows, semiprime rows, greedy disjoint count", n, prime_rows, len(rows)-prime_rows, len(matching))


if __name__ == "__main__":
    check_margins()
    check_controls()
