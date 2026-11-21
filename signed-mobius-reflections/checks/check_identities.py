"""Exact checks of the tag collapse, radical cutoff, and sharp-box realization."""
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod


def distinct_primes(n):
    result = []
    divisor = 2
    while divisor * divisor <= n:
        if n % divisor == 0:
            result.append(divisor)
            while n % divisor == 0:
                n //= divisor
        divisor += 1 if divisor == 2 else 2
    if n > 1:
        result.append(n)
    return result


def signed_divisors(primes):
    divisors = {1: 1}
    for prime in primes:
        divisors.update({d*prime: -mu for d, mu in divisors.items()})
    return divisors


def exp_twice_kernel(primes):
    # exp(2K) is rational even though K is a real linear combination of logs.
    radical = prod(primes)
    value = Fraction(1)
    for d, mu in signed_divisors(primes).items():
        if d*d <= radical:
            value *= Fraction(radical, d*d)**mu
    return value


def main():
    checked = tag_checks = quartics = 0
    for t in range(2, 20001):
        primes = distinct_primes(t)
        radical = prod(primes)
        divisors = signed_divisors(primes)
        value = exp_twice_kernel(primes)
        if len(primes) % 2:
            assert value == (radical if len(primes) == 1 else 1)
        if len(primes) == 2:
            assert value == primes[0]**2
        if len(primes) == 4:
            minimum = min(Fraction(primes[0]**2), Fraction(radical, primes[-1]**2))
            assert value == 1/max(Fraction(1), minimum)**2
            quartics += 1
        if len(primes) >= 3 and primes[-1]**2 > radical:
            assert value == 1
        for cutoff in {1, isqrt(t), isqrt(radical), t//3, max(1, isqrt(t)//2)}:
            full = sum(mu for d, mu in divisors.items() if d <= cutoff)
            for s in primes:
                shell = sum(mu for d, mu in divisors.items()
                            if gcd(d, s) == 1 and d <= cutoff < s*d)
                assert full == shell
                tag_checks += 1
        checked += 1
    sextics = {}
    for factors in combinations([3, 5, 7, 11, 13, 17, 23, 41, 97, 199, 5003], 6):
        value = exp_twice_kernel(factors)
        sign = (value > 1) - (value < 1)
        sextics.setdefault(sign, factors)
        if len(sextics) == 3:
            break
    assert set(sextics) == {-1, 0, 1}
    for factors in sextics.values():
        assert all(distinct_primes(p) == [p] for p in factors)
    # In hundredths of log t, enumerate every subset of the five-factor cell.
    cell = (8, 20, 21, 24, 27)
    subsets = [(sum(group), (-1)**k) for k in range(6)
               for group in combinations(cell, k)]
    assert max(x for x, _ in subsets if x <= 50) == 49
    assert min(x for x, _ in subsets if x >= 50) == 51
    assert sum(sign*(100-x) for x, sign in subsets if x <= 50) == 200
    # Choose cutoffs that exclude every divisor lacking r and every divisor
    # containing r and v. Then test the lower construction independently.
    cases = 0
    for b, v, r in [(15, 41, 1009), (45, 101, 10007), (105, 127, 65537)]:
        primes = distinct_primes(b)
        assert gcd(b, r*v) == 1
        for h in range(1, b+1):
            lo, hi = b*v+1, r*h
            if not (lo <= r and hi < r*v):
                continue
            exact = sum(mu for e, mu in signed_divisors([*primes, v, r]).items()
                        if lo <= e <= hi)
            g = sum(mu for d, mu in signed_divisors(primes).items() if d <= h)
            assert exact == -g
            cases += 1
    print(f'{checked} integer radicals, {tag_checks} tag/cutoff identities, '
          f'{quartics} quartic rows, {cases} sharp-box realizations')
    print('Sextic examples by sign:', sextics)
    print('All 32 five-factor subset weights checked.')


if __name__ == '__main__':
    main()
