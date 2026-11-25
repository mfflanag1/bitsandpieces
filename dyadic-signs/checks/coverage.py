"""Fraction of k <= X covered by the seed-and-transport mechanism for p = 11, 13:
k covered iff k-2 is divisible by a seed index (prime seeds only, or all odd seed indices).
Seed detection by 60-digit floating point (phase test only; no rows are built here)."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mpmath as mp
from merge_check import params
mp.mp.dps = 40
X = 10**6
def sieve_primes(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** .5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return s
isp = sieve_primes(X)
for p in (11, 13):
    P = params(p)
    kap, rho, H, sh = mp.log(P['c0']) / P['T'], P['rho'], P['H'], P['shift']
    seeds_prime, seeds_all = [], []
    for n in range(5, X, 2):
        if n % 4 == 3 and sh is None:
            continue
        ph = ((n + 1) // 2) * rho + (mp.mpf(sh) / H if n % 4 == 3 else 0)
        if abs(ph - mp.nint(ph)) < kap:
            seeds_all.append(n)
            if isp[n]:
                seeds_prime.append(n)
    for name, seeds in (('prime', seeds_prime), ('all odd', seeds_all)):
        cov = bytearray(X + 1)
        for s in seeds:
            cov[s::s] = b'\x01' * len(range(s, X + 1, s))
        frac = sum(cov[1:X - 1]) / (X - 2)     # n = k-2 in [1, X-2]
        print(f"p={p} {name} seed indices: {len(seeds)}; covered fraction of k <= {X}: {frac:.4f}")
