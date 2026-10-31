"""Exact ladder certificate B_s (manuscript Cor. 5.4, eq. 39) and frontier, s = 1..12."""
from fractions import Fraction as Fr
import math

def Q(M):
    q = Fr(1)
    for m in range(2, M + 1):
        q *= Fr(2 * m, 2 * m - 1)
    return q

def B(s):
    if s == 1:
        return Fr(1)
    h = -(-s // 2)
    return 1 + Fr(2 * (s - 1), 3 * h) * Q(h) * Fr(s - 1, s) ** (s - h)

def B_bruteforce(s, Mmax=60):
    """max over ladder length M of 1 + 2(M-1)P_{M,s}/3 with k_m = min(s-1, 2m-2); also 2Q_M/3 seed form."""
    best = Fr(1)
    for M in range(1, Mmax + 1):
        P = Fr(1)
        for m in range(2, M + 1):
            k = min(s - 1, 2 * m - 2)
            P *= Fr(k, k + 1)
        best = max(best, 1 + Fr(2 * (M - 1), 3) * P)
    return best

assert B(6) == Fr(493, 243)
c = math.sqrt(2 * math.pi) / (3 * math.sqrt(math.e))
print("s, B_s (exact), B_s float, brute-force check, sqrt(s/6), c*sqrt(s), 3s^2")
for s in range(1, 13):
    b = B(s)
    assert b == B_bruteforce(s), s
    print(s, b, f"{float(b):.6f}", "ok", f"{math.sqrt(s/6):.4f}", f"{c*math.sqrt(s):.4f}", 3 * s * s)
