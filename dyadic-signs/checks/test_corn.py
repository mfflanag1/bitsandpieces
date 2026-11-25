import sys
sys.path.insert(0, '.')
from c5_rows import cornacchia, PR
from math import isqrt
def sqfree_part(n):
    D = 1; q = 2
    while q*q <= n:
        e = 0
        while n % q == 0: n//=q; e+=1
        if e % 2: D *= q
        q += 1
    return D*n
for k in range(5, 15):
    N = 1 << k
    found = {}
    for x in range(1, N//2, 2):
        D = sqfree_part(x*(N-x))
        found[D] = x
    ok = 0
    for D, x in found.items():
        sol = cornacchia(D, 1 << (2*k-2), 2*k-2)
        assert sol is not None, (k, D)
        U, V = sol
        assert (N>>1) - U == x, (k, D, x, U)
        ok += 1
    # negatives: squarefree D = 7 mod 8 below N^2/4 not in found
    neg = 0
    for D in range(7, min(N*N//4, 20000), 8):
        if D in found: continue
        if any(D % (q*q) == 0 for q in range(3, isqrt(D)+1, 2)): continue
        assert cornacchia(D, 1 << (2*k-2), 2*k-2) is None, (k, D)
        neg += 1
    print(k, len(found), 'rows recovered', ok, 'negatives', neg)
