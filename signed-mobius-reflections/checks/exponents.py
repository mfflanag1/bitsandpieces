"""Rational enclosures for the exponents used in the note.

Certifies, with outward-rounded rational arithmetic:
  delta = 1 - (1 + log log 2)/log 2 in (0.0860713320, 0.0860713321)
  lambda = 2 log(1/log 2)/log 2 - 1 in (0, 1), and q = 2/h = 1/log 2 > lambda
  the Cauchy-Schwarz exponent (1 - lambda + q + 2/h)/2 equals 2 - delta
  beta_* = 2 log(1/log 2)/log 2 in (1.0575327458, 1.0575327459)
  the tail parameters: z = 1.005 satisfies 1 < z < 3/(2 sqrt 2),
  theta = (1 + 2 sqrt2 z)/2 < 2, 10 log z < delta and 2 e z < 8.
Standard library only.
"""
from fractions import Fraction as F


def log_enclosure(x, terms=40):
    """Rational interval containing log x for rational x >= 1."""
    assert x >= 1
    k = 0
    while x > 2:
        x /= 2
        k += 1
    z = (x - 1) / (x + 1)
    lo = 2 * sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    hi = lo + 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    if k:
        l2lo, l2hi = log_enclosure(F(2), terms)
        lo, hi = lo + k * l2lo, hi + k * l2hi
    return lo, hi


def exp_lower(x, terms=30):
    return sum(x ** j / _fact(j) for j in range(terms))


def _fact(n):
    out = 1
    for j in range(2, n + 1):
        out *= j
    return out


def main():
    l2lo, l2hi = log_enclosure(F(2))
    alo, ahi = 1 / l2hi, 1 / l2lo            # a = 1/log 2
    lalo, lahi = log_enclosure(alo)[0], log_enclosure(ahi)[1]   # log a = -log log 2
    # delta = 1 - a(1 - log a)
    dlo = 1 - ahi * (1 - lalo)
    dhi = 1 - alo * (1 - lahi)
    assert F(860713320, 10**10) < dlo < dhi < F(860713321, 10**10)
    # lambda = 2 a log a - 1  (since 1/log 2 = a)
    lamlo, lamhi = 2 * alo * lalo - 1, 2 * ahi * lahi - 1
    assert 0 < lamlo < lamhi < 1
    # q = h 2^lambda with h = 2 log 2 equals a exactly: 2^lambda = 2^(2 log a/log 2 - 1) = a^2/2.
    # So q = 2 log 2 * a^2 / 2 = a. And 2/h = 1/log 2 = a.
    assert alo > lamhi            # q > lambda
    assert alo > 1                # 2/h > 1
    # Cauchy-Schwarz exponent (1 - lambda + 2a)/2 versus 2 - delta = 1 + a(1 - log a):
    # (1 - (2 a log a - 1) + 2a)/2 = 1 + a - a log a, identical as polynomials in (a, log a).
    elo = (1 - lamhi + 2 * alo) / 2
    ehi = (1 - lamlo + 2 * ahi) / 2
    assert elo <= 2 - dlo and 2 - dhi <= ehi and ehi - elo < F(1, 10**9)
    # beta_* = 2 log a / log 2
    blo, bhi = 2 * lalo / l2hi, 2 * lahi / l2lo
    assert F(10575327458, 10**10) < blo < bhi < F(10575327459, 10**10)
    # Tail parameters.
    z = F(1005, 1000)
    # z < 3/(2 sqrt 2)  <=>  8 z^2 < 9
    assert 1 < z and 8 * z * z < 9
    # theta = (1 + 2 sqrt 2 z)/2 < 2  <=>  2 sqrt 2 z < 3, same inequality.
    lzlo, lzhi = log_enclosure(z)
    assert 10 * lzhi < dlo
    e_upper = exp_lower(F(1)) + F(1, 10**20)
    assert 2 * e_upper * z < 8
    print("delta in (%.13f, %.13f)" % (float(dlo), float(dhi)))
    print("lambda in (%.13f, %.13f); q = 2/h = 1/log 2 in (%.13f, %.13f)"
          % (float(lamlo), float(lamhi), float(alo), float(ahi)))
    print("beta_* in (%.13f, %.13f)" % (float(blo), float(bhi)))
    print("Cauchy-Schwarz exponent equals 2 - delta to within %.1e" % float(ehi - elo))
    print("z = 1.005: 8z^2 < 9, 10 log z = %.6f < delta, 2ez < 8" % float(10 * lzhi))
    print("All exponent enclosures passed.")


if __name__ == "__main__":
    main()
