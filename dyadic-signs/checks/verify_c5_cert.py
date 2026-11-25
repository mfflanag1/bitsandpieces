"""Re-verify data/c5_certificate.txt with no other input.

Each line: k flag D_1 ... D_21.  For every D we rebuild an odd x < 2^(k-1) with
x (2^k - x) = D V^2 (Cornacchia), check D squarefree, 83-smooth, D = 7 mod 8, check the
identity exactly, and check that the 21 F2 vectors (odd primes <= 83 dividing D) are
independent.  Rank 21 = codim 1 = the orthogonal complement of the chi_8 vector, so every
e_p + b(p) e_3 (p <= 83) lies in the row span: every admissible h at 2^k agrees at all odd
primes <= 83 with 1 (if h(3) = 1) or chi_8 (if h(3) = -1).
usage: python3 -I -B verify_c5_cert.py CERTFILE"""
import sys
from math import isqrt
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from c5_rows import cornacchia, PR, IX, BVEC, vec

seen = set()
for line in open(sys.argv[1]):
    f = line.split()
    k, flag, Ds = int(f[0]), int(f[1]), list(map(int, f[2:]))
    assert flag == 1 and len(Ds) == 21
    N = 1 << k
    basis = {}
    for D in Ds:
        t = D
        for p in PR:
            if t % p == 0:
                t //= p
                assert t % p != 0
        assert t == 1 and D % 8 == 7
        sol = cornacchia(D, 1 << (2 * k - 2), 2 * k - 2)
        assert sol is not None, (k, D)
        U, V = sol
        x = (N >> 1) - U
        assert 0 < x < N // 2 and x % 2 == 1 and x * (N - x) == D * V * V
        v = vec(D)
        assert bin(v & BVEC).count('1') % 2 == 0
        w = v
        while w and (w.bit_length() - 1) in basis:
            w ^= basis[w.bit_length() - 1]
        assert w, (k, D, 'dependent')
        basis[w.bit_length() - 1] = w
    assert len(basis) == 21
    seen.add(k)
assert seen == set(range(8, 2051)), sorted(set(range(8, 2051)) - seen)[:10]
print("certificate verified for every k in [8, 2050]:", len(seen), "exponents, 21 explicit rows each")
