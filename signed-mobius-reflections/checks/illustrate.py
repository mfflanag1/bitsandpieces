"""Numerical illustration (not a proof) of the quantities in Theorems 1.1 and 1.3.

For a few even N it prints, in units of M = N S(N) (S the Goldbach singular series):
  A(N)  = sum_{p<N} log p |M_u(N-p)|,   u = sqrt(N)/2       (Theorem 1.1, absolute mass)
  K(N)  = sum_{p<N} log p K(N-p)                            (Theorem 1.3, should tend to 1)
  G/2   = half the ordered log-weighted Goldbach count
  Eodd3 = sum of log p |K(N-p)| over omega(N-p) odd >= 3   (identically 0)
Standard library, floating point.
"""
from math import log, sqrt


def spf_table(n):
    spf = list(range(n + 1))
    for i in range(2, int(n ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def distinct(n, spf):
    out = []
    while n > 1:
        p = spf[n]
        out.append(p)
        while n % p == 0:
            n //= p
    return out


def sqfree_divs(primes):
    divs = [(1, 1)]
    for p in primes:
        divs += [(d * p, -m) for d, m in divs]
    return divs


def main():
    Ns = [10 ** 5, 2 ** 18, 10 ** 6, 2 ** 21]
    spf = spf_table(max(Ns) + 1)
    c2 = 1.0
    for p in range(3, len(spf)):
        if spf[p] == p:
            c2 *= 1 - 1 / (p - 1) ** 2
    print(" N         A/M      K/M      (G/2)/M  Eodd3")
    for N in Ns:
        S = 2 * c2
        for p in distinct(N, spf):
            if p > 2:
                S *= (p - 1) / (p - 2)
        M = N * S
        u = sqrt(N) / 2
        A = Ksum = G = Eodd = 0.0
        for p in range(2, N):
            if spf[p] != p:
                continue
            t = N - p
            lp = log(p)
            if t == 1:
                continue
            primes = distinct(t, spf)
            divs = sqfree_divs(primes)
            A += lp * abs(sum(m for d, m in divs if d <= u))
            D = 1
            for q in primes:
                D *= q
            rD = sqrt(D)
            K = sum(m * log(rD / d) for d, m in divs if d <= rD)
            Ksum += lp * K
            if len(primes) == 1 and primes[0] == t:
                G += lp * log(t)
            if len(primes) % 2 == 1 and len(primes) >= 3:
                Eodd += lp * abs(K)
        print(f" {N:<9d} {A / M:8.4f} {Ksum / M:8.4f} {G / 2 / M:8.4f}  {Eodd:.1e}")


if __name__ == "__main__":
    main()
