"""Independent full F2 elimination of the reflection system at 2^k, 3 <= k <= 15.
Reports the primes p >= 11 that are NOT forced (some admissible h has h(p) != model(p))."""
import sys
def primes_upto(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2, int(n**.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
def odd_val_primes(n, spf):
    out = []
    while n > 1:
        q = spf[n]; e = 0
        while n % q == 0: n //= q; e += 1
        if e % 2: out.append(q)
    return out
kmax = int(sys.argv[1])
NMAX = 1 << kmax
spf = list(range(NMAX+1))
for i in range(2, int(NMAX**.5)+1):
    if spf[i] == i:
        for j in range(i*i, NMAX+1, i):
            if spf[j] == j: spf[j] = i
for k in range(3, kmax+1):
    N = 1 << k
    P = [p for p in primes_upto(N) if p > 2]
    ix = {p: i for i, p in enumerate(P)}
    basis = {}
    def reduce(v):
        while v:
            t = v.bit_length()-1
            if t in basis: v ^= basis[t]
            else: return v
        return 0
    for x in range(1, N//2, 2):
        v = 0
        for q in odd_val_primes(x, spf) + odd_val_primes(N-x, spf):
            v ^= 1 << ix[q]
        w = reduce(v)
        if w: basis[w.bit_length()-1] = w
    b = lambda p: 1 if p % 8 in (3, 5) else 0
    unforced = [p for p in P if p >= 5 and reduce((1 << ix[p]) ^ (b(p) << ix[3]))]
    small = [p for p in unforced if p < 11]
    assert not small, (k, small)   # 5, 7 always forced
    least = unforced[0] if unforced else None
    print(k, 'rank', len(basis), 'nprimes', len(P), 'least unforced', least,
          'least/N', round(least/N, 4) if least else None,
          'unforced(first 20):', unforced[:20] if k <= 11 else len(unforced))
