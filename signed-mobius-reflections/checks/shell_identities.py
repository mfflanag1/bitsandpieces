"""Exact integer checks of the combinatorial identities used in the note.

Equation numbers refer to paper/signed_mobius_reflections.pdf.
  (1) Smooth/rough splitting of a tagged two-cutoff Mobius sum, equation (4).
  (2) The full-shell realization, equation (7):
      M_Q(t) = -V0(b, Q/r) + mu(v) sum_{l|b, slv>Q} mu(l), on small analogues
      satisfying the size hypotheses of Section 4, and the tag identity (2).
  (3) M_R(2^k b) = M_R(b) - [k >= 1] M_{R/2}(b), equation (6).
  (4) Lambda_Q(bm) = sum_{d | m} mu(d) H_a(log(Q/d)), equation (8), after exponentiation.
  (5) int_1^b V0(b,R) dR/R = Lambda(b), equation (5), after exponentiation.
Standard library only.
"""
import random
from fractions import Fraction
from math import gcd, isqrt, prod


def factor(n):
    out, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def sqfree_divisors(primes):
    divs = {1: 1}
    for p in primes:
        divs.update({d * p: -m for d, m in list(divs.items())})
    return divs


def is_prime(n):
    return n > 1 and factor(n) == {n: 1}


def V(n, R):
    return sum(m for d, m in sqfree_divisors(factor(n)).items() if d <= R)


def check_splitting():
    count = 0
    for t in range(2, 6001):
        f = factor(t)
        for s in f:
            n = t // s
            for y in (2, 3, 5, 7, 13):
                b = prod(p ** k for p, k in factor(n).items() if p <= y)
                m = n // b
                a_primes = [p for p in factor(b) if p != s]
                d_primes = [p for p in factor(m) if p != s]
                for E1, E2 in ((Fraction(isqrt(t), s), isqrt(t)), (1, 7), (3, 40)):
                    lhs = sum(mu for e, mu in sqfree_divisors(list(f)).items()
                              if gcd(e, s) == 1 and E1 < e <= E2)
                    rhs = 0
                    for d, mud in sqfree_divisors(d_primes).items():
                        rhs += mud * sum(mul for l, mul in sqfree_divisors(a_primes).items()
                                         if E1 < l * d <= E2)
                    assert lhs == rhs, (t, s, y, E1, E2)
                    count += 1
    return count


def check_realization(trials=3000, seed=1):
    """Random small analogues of the Section 4 configuration t = s*b*r*v.

    Size hypotheses (as in the proof): every divisor containing r and a v-prime
    exceeds Q; r > Q/s; any divisor of b*v missing a v-prime is at most Q/s;
    b*v <= Q.  Under them H = -V0(b, Q/r) + mu(v) * sum_{l|b, s*l*v > Q} mu(l).
    """
    rng = random.Random(seed)
    odd_primes = [p for p in range(3, 8000) if is_prime(p)]
    count = 0
    while count < trials:
        b_primes = rng.sample(odd_primes[:4], rng.randint(2, 3))
        b = prod(b_primes) * rng.choice([1, 3])
        s = rng.choice([p for p in odd_primes if p > b][:10])
        rest = [p for p in odd_primes if p > s][:30]
        vparts = [rng.choice(rest)] if rng.random() < 0.5 else rng.sample(rest, 2)
        v = prod(vparts)
        vmin, vmax = min(vparts), max(vparts)
        lo = max(b * v, s * (b * v // vmin))
        hi = s * b * v - 1
        if lo > hi:
            continue
        Q = rng.randint(lo, hi)
        r = max(Q // s, vmax) + 1
        while not is_prime(r):
            r += 1
        if r > Q or r * vmin <= Q:
            continue
        t = s * b * r * v
        primes_t = list(factor(b)) + [s, r] + vparts
        H = sum(mu for e, mu in sqfree_divisors(primes_t).items()
                if gcd(e, s) == 1 and Q / s < e <= Q)
        bp = list(factor(b))
        A = sum(mu for l, mu in sqfree_divisors(bp).items() if r * l <= Q)
        muv = (-1) ** len(vparts)
        Fv = sum(mu for l, mu in sqfree_divisors(bp).items() if s * l * v > Q)
        assert H == -A + muv * Fv, (b, s, r, v, Q)
        assert H == V(t, Q)          # tag identity: equals the untagged M_Q(t)
        count += 1
    return count


def check_two_adic():
    count = 0
    for b in range(1, 1500, 2):
        for k in range(0, 5):
            for R in (1, 2, 3, 7, 10, 31, 64, 100, 333):
                n = 2 ** k * b
                rhs = V(b, R) - (V(b, Fraction(R, 2)) if k >= 1 else 0)
                assert V(n, R) == rhs
                count += 1
    return count


def check_integrated_split():
    """exp(Lambda_Q(t)) = prod_{d|m} prod_{l|a} (Q/(dl))_+^{mu(d)mu(l)} for t = b m."""
    count = 0
    for t in range(2, 4001):
        f = factor(t)
        for y in (2, 3, 7):
            for Q in (5, isqrt(t), 2 * isqrt(t) + 1):
                lhs = Fraction(1)
                for d, mu in sqfree_divisors(list(f)).items():
                    if d <= Q:
                        lhs *= Fraction(Q, d) ** mu
                a = [p for p in f if p <= y]
                mp = [p for p in f if p > y]
                rhs = Fraction(1)
                for d, mud in sqfree_divisors(mp).items():
                    for l, mul in sqfree_divisors(a).items():
                        if d * l <= Q:
                            rhs *= Fraction(Q, d * l) ** (mud * mul)
                assert lhs == rhs
                count += 1
    return count


def check_integral_identity():
    """int_1^b V0(b,R) dR/R = sum_{l|b} mu(l) log(b/l) = Lambda(b)."""
    count = 0
    for b in range(2, 5000):
        f = factor(b)
        val = Fraction(1)
        for l, mu in sqfree_divisors(list(f)).items():
            val *= Fraction(b, l) ** mu
        expected = list(f)[0] if len(f) == 1 else 1
        assert val == expected
        count += 1
    return count


def main():
    print(f"(1) tagged smooth/rough splitting: {check_splitting()} cases passed")
    print(f"(2) full-shell realization and tag identity: {check_realization()} random cases passed")
    print(f"(3) 2-adic odd-cofactor identity: {check_two_adic()} cases passed")
    print(f"(4) integrated smooth/rough splitting: {check_integrated_split()} cases passed")
    print(f"(5) integral of V0 equals von Mangoldt: {check_integral_identity()} cases passed")


if __name__ == "__main__":
    main()
