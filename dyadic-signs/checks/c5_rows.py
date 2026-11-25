"""Explicit-row certificate for: every odd prime p <= 83 is forced at 2^k, 8 <= k <= 2050.

For each k we choose 21 squarefree 83-smooth D = 7 mod 8 whose F2 vectors are independent,
build for each an explicit odd x < 2^(k-1) with x (2^k - x) = D V^2 (V odd) by Cornacchia's
algorithm, and verify the identity in exact integers.  The order table of review_rank is used
ONLY to propose candidate D; every row is verified directly, so the certificate does not
depend on the order table, on the class-group criterion, or on Cornacchia being complete.

Rank 21 suffices: every row vector is orthogonal to chi_8's vector b (b(q)=1 iff q = 3,5 mod 8),
and the 22 odd primes <= 83 give a 22-dim space, so rank 21 means the row span is the whole
orthogonal complement of b, which contains every e_p + b(p) e_3.

usage: python3 c5_rows.py ORDERS_FILE WORKER NWORKERS OUTFILE
"""
import sys
from math import isqrt

PR = [p for p in range(3, 84) if all(p % q for q in range(2, p))]
assert len(PR) == 22
IX = {p: i for i, p in enumerate(PR)}
BVEC = sum(1 << IX[p] for p in PR if p % 8 in (3, 5))


def vec(D):
    v = 0
    for p in PR:
        if D % p == 0:
            v |= 1 << IX[p]
    return v


def sqrt_mod_2n(a, n):
    """All square roots of a (a = 1 mod 8) modulo 2^n, n >= 3."""
    assert a % 8 == 1 and n >= 3
    r = 1
    for j in range(3, n):
        # r^2 = a mod 2^j; lift to mod 2^(j+1)
        if (r * r - a) % (1 << (j + 1)):
            r += 1 << (j - 1)
    mod = 1 << n
    assert (r * r - a) % mod == 0
    return sorted({r % mod, (-r) % mod, (r + (mod >> 1)) % mod, (-r + (mod >> 1)) % mod})


def cornacchia(D, m, n):
    """Odd U, V > 0 with U^2 + D V^2 = m = 2^n, or None."""
    lim = isqrt(m)
    for r0 in sqrt_mod_2n((-D) % (1 << n), n):
        a, b = m, r0
        while b > lim:
            a, b = b, a % b
        x = b
        rest = m - x * x
        if rest <= 0 or rest % D:
            continue
        y2 = rest // D
        y = isqrt(y2)
        if y * y == y2 and x % 2 == 1 and y % 2 == 1:
            return x, y
    return None


def main():
    orders_file, worker, nworkers, outfile = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    by_order = {}
    for line in open(orders_file):
        D, o = map(int, line.split())
        if o:
            by_order.setdefault(o, []).append(D)
    for o in by_order:
        by_order[o].sort()
    out = open(outfile, 'w')
    bad = []
    for k in range(8, 2051):
        if k % nworkers != worker:
            continue
        m = k - 2
        divs = [o for o in by_order if (2 * m) % o == 0]
        cands = sorted(D for o in divs for D in by_order[o])
        basis = {}
        chosen = []
        N = 1 << k
        for D in cands:
            v = vec(D)
            w = v
            while w:
                t = w.bit_length() - 1
                if t in basis:
                    w ^= basis[t]
                else:
                    break
            if not w:
                continue
            # independent: build the explicit row before accepting it
            sol = cornacchia(D, 1 << (2 * k - 2), 2 * k - 2)
            if sol is None:
                bad.append((k, D))
                continue
            U, V = sol
            x = (N >> 1) - U
            assert x > 0 and x % 2 == 1 and x * (N - x) == D * V * V
            assert bin(v & BVEC).count('1') % 2 == 0  # orthogonal to chi_8 vector
            basis[w.bit_length() - 1] = w
            chosen.append(D)
            if len(basis) == 21:
                break
        ok = len(basis) == 21
        out.write(f"{k} {int(ok)} {' '.join(map(str, chosen))}\n")
        out.flush()
        if not ok:
            bad.append((k, 'rank', len(basis)))
    out.write(f"# bad {bad}\n")
    out.close()


if __name__ == '__main__':
    main()
