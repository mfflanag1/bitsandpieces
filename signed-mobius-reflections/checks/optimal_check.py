"""Rational parameter and finite first-moment checks for the sharp cutoff."""
from fractions import Fraction as F
# lg and small_log below are copied verbatim from the source switch_check.py (inlined so the file runs under python3 -I).
from functools import cache
def small_log(x):
    z = (x-1)/(x+1)
    lo = 2*sum(z**(2*k+1)/(2*k+1) for k in range(11))
    hi = lo + 2*z**23/(23*(1-z*z))
    return lo,hi


log2lo,log2hi=small_log(F(2))
scale=10**12


@cache
def lg(x):
    if x < 1:
        lo,hi=lg(1/x)
        return -hi,-lo
    k=0
    while x>2:
        x=x/2
        k+=1
    lo,hi=small_log(x)
    lo+=k*log2lo
    hi+=k*log2hi
    return F((lo*scale).__floor__(),scale),F((hi*scale).__ceil__(),scale)



def check_constants():
    log2_low, log2_high = lg(F(2))
    a_low, a_high = 1 / log2_high, 1 / log2_low
    loga_low, loga_high = lg(a_low)[0], lg(a_high)[1]
    assert a_low * a_low > 2 and a_high < 2
    delta_low = 1 - a_high * (1 - loga_low)
    delta_high = 1 - a_low * (1 - loga_high)
    beta_low = 2 * loga_low / log2_high
    beta_high = 2 * loga_high / log2_low
    assert F(86071332, 10**9) < delta_low < delta_high < F(86071333, 10**9)
    assert F(1057532745, 10**9) < beta_low < beta_high < F(1057532746, 10**9)


def check_split():
    # Nearby rational tilts permit exact finite checks of both inequalities.
    v, u = F(18, 25), F(36, 25)
    nmax, cutoff, threshold = 2000, 19, 3
    factors = [[] for _ in range(nmax + 1)]
    for p in range(2, nmax + 1):
        if not factors[p]:
            for n in range(p, nmax + 1, p):
                power, exponent = p, 1
                while n % (power * p) == 0:
                    power *= p
                    exponent += 1
                factors[n].append((p, exponent))
    low = high = weighted = euler = F(0)
    for t in range(1, nmax + 1):
        primes = factors[t]
        if primes and primes[-1][0] > cutoff:
            continue
        divisors = [(1, 1)]
        for p, _ in primes:
            divisors += [(d*p, -s) for d, s in divisors if d*p <= cutoff]
        m = sum(s for _, s in divisors)
        omega = sum(e for _, e in primes)
        weighted += v**omega * m*m / t
        euler += u**omega / t
        if omega <= threshold:
            low += F(abs(m), t)
        else:
            high += F(abs(m), t)
    assert low <= v**(-threshold) * weighted
    assert high**2 <= (u*v)**(-threshold) * weighted * euler
    assert low and high


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check_constants()
    check_split()
    print('Both moment inequalities passed. Rational intervals certify delta and beta to nine decimal places.')
