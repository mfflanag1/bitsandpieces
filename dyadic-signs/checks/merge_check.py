"""Independent exact checks for the merged dyadic-signs manuscript.

All identities are checked with Python integers.  Floating point (mpmath, 60 digits)
is used only to choose candidate parameters; every candidate is then re-checked exactly.

Notation as in the manuscript: p >= 11 prime, x = p-4, s = p-8, D = p s = x^2-16,
R = Z[w], w = (1+sqrt D)/2, elements stored as pairs (alpha, beta) = alpha + beta w.
"""
import sys
from math import isqrt, gcd
import mpmath as mp

mp.mp.dps = 60


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        y = pow(a, d, n)
        if y in (1, n - 1):
            continue
        for _ in range(r - 1):
            y = y * y % n
            if y == n - 1:
                break
        else:
            return False
    return True


def mul(u, v, D):
    a, b = u
    c, d = v
    return (a * c + b * d * ((D - 1) // 4), a * d + b * c + b * d)


def pw(u, n, D, mod=None):
    r = (1, 0)
    while n:
        if n & 1:
            r = mul(r, u, D)
            if mod:
                r = (r[0] % mod, r[1] % mod)
        u = mul(u, u, D)
        if mod:
            u = (u[0] % mod, u[1] % mod)
        n >>= 1
    return r


def conj(u):
    # conj(alpha + beta w) = alpha + beta (1 - w) = (alpha + beta) - beta w
    return (u[0] + u[1], -u[1])


def VU(g):
    # g = (V + U sqrt D)/2 with V = 2 alpha + beta, U = beta
    return 2 * g[0] + g[1], g[1]


def pell(D):
    """Least positive solution of e^2 - D f^2 = 1 (continued fraction of sqrt D)."""
    a0 = isqrt(D)
    m, d, a = 0, 1, a0
    h1, h = 1, a0
    k1, k = 0, 1
    while True:
        if h * h - D * k * k == 1:
            return h, k
        m = d * a - m
        d = (D - m * m) // d
        a = (a0 + m) // d
        h1, h = h, a * h + h1
        k1, k = k, a * k + k1


def params(p):
    x, s = p - 4, p - 8
    D = p * s
    assert D == x * x - 16 and D % 8 == 1 and isqrt(D) ** 2 != D
    if x % 3 == 0:
        b, d, M = 3, 1, 3
    else:
        assert s % 3 == 0
        b, d, M = x * x, 3, x
    assert M % 2 == 1 and x % M == 0 and b > d and (b - d) % 4 == 2 and s % d == 0
    e, f = pell(D)
    eps = (e - f, 2 * f)  # e + f sqrt D in the w-basis
    assert VU(eps) == (2 * e, 2 * f)
    # least H with eps^H scalar mod M R
    H, cur = 1, (eps[0] % M, eps[1] % M)
    while cur[1] % M != 0:
        cur = mul(cur, eps, D)
        cur = (cur[0] % M, cur[1] % M)
        H += 1
    a = ((x - 1) // 2, 1)
    assert mul(a, conj(a), D) == (4, 0)  # norm 4
    sD = mp.sqrt(D)
    c0 = mp.sqrt((mp.sqrt(b) + mp.sqrt(d)) / (mp.sqrt(b) - mp.sqrt(d)))
    leps = mp.log(e + f * sD)
    T = H * leps
    assert mp.log(c0) < T / 2  # J = c0 always
    delta = mp.log(c0) / (2 * T)
    rho = mp.log((x + sD) / 4) / T
    # shift t' in [0,H) with M | Tr(eps^t')  (needed for ell = 3 mod 4)
    shift = None
    for t in range(H):
        V, _ = VU(pw(eps, t, D))
        if V % M == 0:
            shift = t
            break
    return dict(p=p, x=x, s=s, D=D, b=b, d=d, M=M, e=e, f=f, eps=eps, H=H, a=a,
                c0=c0, T=T, delta=delta, rho=rho, shift=shift)


def rows_from(P, m, j_exp, N):
    """Build gamma = a^m eps^j_exp, return the two rows after all exact checks."""
    D, b, d, M, p, s = P['D'], P['b'], P['d'], P['M'], P['p'], P['s']
    am = pw(P['a'], m, D)
    eps = P['eps']
    if j_exp < 0:
        eps = conj(eps)  # eps^{-1} = conj(eps) since norm 1
    g = mul(am, pw(eps, abs(j_exp), D), D)
    V, U = VU(g)
    assert V > 0 and U % 2 == 1 and V % 2 == 1
    assert V * V - D * U * U == 2 * N
    assert V % M == 0
    U = abs(U)
    if not d * V * V > b * D * U * U:
        return None
    assert (V * V) % b == 0 and (D * U * U) % d == 0
    A = (b - d) // 2
    c = V * V // b
    B2 = c - D * U * U // d
    assert B2 % 2 == 0
    B = B2 // 2
    a1 = s * U * U // d
    r1 = (p * a1 * A, b * B)
    r2 = (c * A, d * B)
    for y in r1 + r2:
        assert y > 0 and y % 2 == 1
    assert sum(r1) == N and sum(r2) == N
    prod = r1[0] * r1[1] * r2[0] * r2[1]
    assert prod == D * (U * V * A * B) ** 2
    return r1, r2


def transport(r, n):
    x, y = r
    N = x + y
    a0 = N // 4
    u = N // 2 - x
    C0, C1 = 2, u
    L0, L1 = 0, 1
    for _ in range(n - 1):
        C0, C1 = C1, u * C1 - a0 * a0 * C0
        L0, L1 = L1, u * L1 - a0 * a0 * L0
    C, L = (C1, L1) if n >= 1 else (C0, L0)
    v, w = 2 * a0 ** n + C, 2 * a0 ** n - C
    assert v > 0 and w > 0 and v % 2 == 1 and w % 2 == 1
    assert v + w == 4 * a0 ** n
    assert v * w == x * y * L * L and L % 2 == 1
    return v, w


def sqfree_part_is(prod, D):
    q, r = divmod(prod, D)
    return r == 0 and isqrt(q) ** 2 == q


def scan(P, ell_max, build_max):
    """Count primes ell <= ell_max landing in the arcs; build exact rows for small ell."""
    rho, c0, T = P['rho'], P['c0'], P['T']
    w = mp.log(c0) / T
    counts = {1: [0, 0], 3: [0, 0]}  # residue -> [hits, total]
    built = []
    for ell in range(5, ell_max + 1, 2):
        if not is_prime(ell):
            continue
        r4 = ell % 4
        m = (ell + 1) // 2
        if r4 == 3 and P['shift'] is None:
            counts[3][1] += 1
            continue
        tshift = 0 if r4 == 1 else P['shift']
        phase = m * rho + mp.mpf(tshift) / P['H']
        fr = phase - mp.floor(phase)
        counts[r4][1] += 1
        hit = None
        if fr < w:
            hit = 'pos'
        elif fr > 1 - w:
            hit = 'neg'
        if hit:
            counts[r4][0] += 1
            if ell <= build_max:
                # log eta / T = phase + j  -> want log eta in (0, log c0) or (-log c0, 0)
                j = -int(mp.floor(phase)) if hit == 'pos' else -int(mp.ceil(phase))
                exp_eps = P['H'] * j + tshift
                N = 1 << (ell + 2)
                rr = rows_from(P, m, exp_eps, N)
                assert rr is not None, (P['p'], ell)
                built.append((ell, hit, exp_eps, rr))
    return counts, built


def main():
    ell_max = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    build_max = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    # 1. base relations transported from k = 3
    for k in range(3, 200):
        r1 = transport((1, 7), k - 2)
        r2 = transport((3, 5), k - 2)
        assert sum(r1) == sum(r2) == 1 << k
        assert sqfree_part_is(r1[0] * r1[1], 7) and sqfree_part_is(r2[0] * r2[1], 15)
    print("base rows 1+7, 3+5 transported to every 3 <= k < 200: OK")
    # 2. per-prime parameters, exact witnesses, densities
    print("p  D  (b,d,M)  H  T  delta_p  2delta_p  shift(ell=3 mod 4)  hits/total(1mod4)  pred  hits/total(3mod4)  first_witness_ell")
    total_built = 0
    for p in range(11, 200):
        if not is_prime(p):
            continue
        P = params(p)
        counts, built = scan(P, ell_max, build_max)
        h1, n1 = counts[1]
        h3, n3 = counts[3]
        pred = 2 * mp.log(P['c0']) / P['T']
        # transport each built pair to n = 2, 3
        for ell, hit, ex, (r1, r2) in built[:3]:
            for n in (2, 3):
                t1, t2 = transport(r1, n), transport(r2, n)
                assert sum(t1) == sum(t2) == 1 << (2 + n * ell)
                assert sqfree_part_is(t1[0] * t1[1] * t2[0] * t2[1], P['D'])
        total_built += len(built)
        first = built[0][0] if built else None
        print(f"{p} {P['D']} ({P['b']},{P['d']},{P['M']}) H={P['H']} T={mp.nstr(P['T'],5)} "
              f"delta={mp.nstr(P['delta'],4)} 2delta={mp.nstr(2*P['delta'],4)} shift={P['shift']} "
              f"{h1}/{n1} pred={mp.nstr(pred,4)} obs={h1/max(n1,1):.4f} {h3}/{n3} first={first} built={len(built)}")
    print("total exact two-row certificates built and verified:", total_built)


if __name__ == '__main__':
    main()
