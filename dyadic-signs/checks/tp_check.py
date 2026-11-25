"""Check: (T_p) <=> H even and eps^H = -1 mod MR, and then t0 = H/2; for prime-power M,
(T_p) <=> H even.  Also: composite seed indices (Prop 4.4 does not use primality of ell)."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mpmath as mp
from merge_check import params, is_prime, mul, pw, rows_from

def is_prime_power(n):
    for q in range(3, n + 1, 2):
        if n % q == 0:
            while n % q == 0:
                n //= q
            return n == 1
    return False

stats = {'agree': 0}
for p in [q for q in range(11, 400) if is_prime(q)]:
    P = params(p)
    D, M, H, eps = P['D'], P['M'], P['H'], P['eps']
    eH = pw(eps, H, D, M)
    assert eH[1] % M == 0
    lam = eH[0] % M
    assert (lam * lam) % M == 1            # lambda^2 = 1 mod M
    T = P['shift'] is not None
    crit = (H % 2 == 0) and lam == M - 1
    assert T == crit, (p, H, lam, P['shift'])
    if T:
        assert P['shift'] == H // 2
    if is_prime_power(M):
        assert T == (H % 2 == 0), (p, M, H)
    stats['agree'] += 1
print("(T_p) characterization verified for all", stats['agree'], "primes 11 <= p < 400")

# composite seeds for p = 11
P = params(11)
kap = mp.log(P['c0']) / P['T']
found = []
for ell in range(5, 400, 2):
    if ell % 4 == 3 and P['shift'] is None:
        continue
    t0 = 0 if ell % 4 == 1 else P['shift']
    m = (ell + 1) // 2
    ph = m * P['rho'] + mp.mpf(t0) / P['H']
    j = -int(mp.nint(ph))
    if abs(ph + j) < kap:
        rr = rows_from(P, m, P['H'] * j + t0, 1 << (ell + 2))
        assert rr is not None
        found.append((ell, is_prime(ell)))
print("p=11 seed indices ell < 400 (exact certificates):", found)
