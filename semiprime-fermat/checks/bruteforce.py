"""Independent brute-force sanity test of the candidate-13 bounds.

Counts E_B(X) = #{ n <= X : n = p*q with p, q prime (p = q allowed), B^(n-1) = 1 mod n }
directly from the definition and compares with the three Lean bounds

  (le)      E <= isqrt(X) + sum_{g=1..G} C(g*L, 2) + X*(1+ln X)/G        B >= 2, G >= 1
  (fixed)   E <= X^(3/4) * (3 + L^2 + 2 ln X)                            B >= 2, X >= 4
  (uniform) E <= 10 * X^(3/4) * (1 + (ln X)^2)                           2 <= B <= X, X >= 4

with L = clog2(B) = least k with B <= 2^k.  It also checks the three pieces of the
proof separately (prime squares; distinct primes with gcd(p-1,q-1) = g <= G, per g;
distinct primes with g > G).  No project code is imported.

usage: python3 -I bruteforce13.py
"""
import math
from math import comb, gcd, isqrt

XMAX = 10**6


def clog2(b):
    k = 0
    while (1 << k) < b:
        k += 1
    return k


# smallest-prime-factor sieve
spf = list(range(XMAX + 1))
for i in range(2, isqrt(XMAX) + 1):
    if spf[i] == i:
        for j in range(i * i, XMAX + 1, i):
            if spf[j] == j:
                spf[j] = i

SEMI = []  # (n, p, q) with p <= q primes, n = p*q
for n in range(4, XMAX + 1):
    p = spf[n]
    q = n // p
    if q > 1 and spf[q] == q:
        SEMI.append((n, p, q))
print(f"semiprimes (squares included) up to {XMAX}: {len(SEMI)}")
print(f"  up to 100: {sum(1 for n, _, _ in SEMI if n <= 100)} (expected 34)")


def passing(B, X):
    """All (n, p, q) with n <= X semiprime and B^(n-1) = 1 mod n."""
    out = []
    for n, p, q in SEMI:
        if n > X:
            break
        if pow(B, n - 1, n) == 1:
            out.append((n, p, q))
    return out


def rhs_le(X, B, G):
    L = clog2(B)
    tail = X * (1 + math.log(X)) / G if X > 0 else 0.0
    return isqrt(X) + sum(comb(g * L, 2) for g in range(1, G + 1)) + tail


def rhs_fixed(X, B):
    L = clog2(B)
    return X ** 0.75 * (3 + L * L + 2 * math.log(X))


def rhs_uniform(X):
    return 10 * X ** 0.75 * (1 + math.log(X) ** 2)


EPS = 1e-9  # relative guard for the floating-point right-hand sides
fails = []
checks = 0


def check(label, lhs, rhs, ctx):
    global checks
    checks += 1
    if not lhs <= rhs * (1 - EPS) + 0.0:
        if not lhs <= rhs:
            fails.append((label, lhs, rhs, ctx))


def examine(B, X, Gs, verbose=False):
    P = passing(B, X)
    E = len(P)
    L = clog2(B)
    squares = [t for t in P if t[1] == t[2]]
    distinct = [t for t in P if t[1] != t[2]]
    by_g = {}
    for n, p, q in distinct:
        g = gcd(p - 1, q - 1)
        by_g.setdefault(g, []).append(n)
        # proof step: both primes divide B^g - 1
        check("common divisor p | B^g-1", 0, 0 if (pow(B, g, p) == 1 % p and pow(B, g, q) == 1 % q) else -1,
              (B, X, n))
    check("squares <= isqrt", len(squares), isqrt(X), (B, X))
    for g, ns in by_g.items():
        check("per-g pairs <= C(gL,2)", len(ns), comb(g * L, 2), (B, X, g))
    for G in Gs:
        if G < 1:
            continue
        check("(le)", E, rhs_le(X, B, G), (B, X, G))
        large = sum(len(ns) for g, ns in by_g.items() if g > G)
        check("large-gcd tail", large, X * (1 + math.log(X)) / G, (B, X, G))
    if X >= 4:
        check("(fixed)", E, rhs_fixed(X, B), (B, X))
        if B <= X:
            check("(uniform)", E, rhs_uniform(X), (B, X))
    if verbose:
        G0 = int(round(X ** 0.25))
        while G0 ** 4 > X:
            G0 -= 1
        while (G0 + 1) ** 4 <= X:
            G0 += 1
        G0 = max(G0, 1)
        nsemi = sum(1 for n, _, _ in SEMI if n <= X)
        uni = f"{rhs_uniform(X):.1f}" if (X >= 4 and B <= X) else "n/a (B > X)"
        fx = f"{rhs_fixed(X, B):.1f}" if X >= 4 else "n/a"
        print(f"B={B:>8} X={X:>8} L={L:>2} E={E:>6} (squares {len(squares)}, even {sum(1 for t in P if t[1] == 2)}) "
              f"semiprimes<=X={nsemi:>6} | (le) at G=floor(X^1/4)={G0}: {rhs_le(X, B, G0):.1f} "
              f"| (fixed) {fx} | (uniform) {uni}")
    return E, P


print("\n== reference list: base-2 semiprime pseudoprimes up to 10^4 ==")
E, P = examine(2, 10**4, [1, 10])
print(f"E_2(10^4) = {E}: {[n for n, _, _ in P]}")

print("\n== selected (B, X); every G in {1,2,3,5,floor(X^1/4),isqrt(X),X,2X} ==")
for X in (4, 5, 9, 10, 100, 1000, 10**4, 10**5, 10**6):
    r4 = max(1, int(X ** 0.25))
    Gs = sorted({1, 2, 3, 5, r4, r4 + 1, isqrt(X), X, 2 * X})
    for B in sorted({2, 3, 4, 5, 7, 8, 10, 16, 17, 341, 561, 1023, 1024, 1025, max(2, X - 1), X, X + 1, 2 * X + 1}):
        if B < 2:
            continue
        examine(B, X, Gs, verbose=(X in (100, 10**4, 10**6) and B in (2, 3, 7, 341, 1025, X, X + 1)))

print("\n== exhaustive small sweep: 1 <= X <= 200, 2 <= B <= 2X+1, nine cutoffs G each ==")
for X in range(1, 201):
    r4 = max(1, int(X ** 0.25))
    Gs = sorted({1, 2, 3, 4, 5, r4, isqrt(X), X, X + 1})
    for B in range(2, 2 * X + 2):
        examine(B, X, Gs)

print("\n== replication of the counts quoted in the release REVIEW.md (X = 2048, bases 2..2048) ==")
semi2048 = [(n, p, q) for n, p, q in SEMI if n <= 2048]
tot = sq = ev = mism = 0
for B in range(2, 2049):
    for n, p, q in semi2048:
        ok = pow(B, n - 1, n) == 1
        if p != q:
            g = gcd(p - 1, q - 1)
            if ok != (pow(B, g, n) == 1):
                mism += 1
        if ok:
            tot += 1
            sq += (p == q)
            ev += (p == 2)
print(f"prime products p<=q with pq<=2048: {len(semi2048)}; base-integer combinations: {len(semi2048) * 2047}")
print(f"passing pairs: {tot}; with a prime square: {sq}; with an even semiprime: {ev}")
print(f"distinct-prime products where B^(n-1)=1 and B^g=1 (mod n) disagree: {mism}")

print("\n== where does the absolute bound beat the trivial bound X? ==")
for e in (6, 9, 12, 15, 16, 17, 18, 20):
    X = 10 ** e
    lx = math.log(X)
    print(f"X=1e{e}: (uniform)/X = {10 * X ** -0.25 * (1 + lx * lx):.4g}   "
          f"(fixed, B=2)/X = {X ** -0.25 * (3 + 1 + 2 * lx):.4g}")

print(f"\ninequality checks performed: {checks}")
print(f"violations: {len(fails)}")
for f in fails[:20]:
    print("  VIOLATION", f)
