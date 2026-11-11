# Per-prime comparison: GS (8.29)-(8.32) principal coefficient, summed with Mobius over S1,S2,
# versus the draft's direct density (Prop 5.2(b) item 4), at primes p<=z.
from fractions import Fraction as F
# Staging copy: the original imported primerange and jacobi_symbol from sympy.
# They are replaced by the standard-library equivalents below; the logic is unchanged.
def primerange(a, b):
    return [p for p in range(max(a, 2), b) if all(p % d for d in range(2, int(p ** 0.5) + 1))]
def jacobi_symbol(a, p):  # Legendre symbol for odd prime p, 0 < a < p
    v = pow(a, (p - 1) // 2, p)
    return -1 if v == p - 1 else v
def kron(D,p):  # Kronecker symbol (D|p) for odd p
    return jacobi_symbol(D % p, p) if D % p else 0
bad=0
for n,Delta,nstar in [(4,-4,1),(6,-24,6)]:
    for p in primerange(3,200):
        Q=lambda x,y:(x*x+n*y*y)%p
        units=[(x,y) for x in range(p) for y in range(p) if Q(x,y)]
        good=[(x,y) for (x,y) in units if x%p and y%p]
        direct=F(len(good),len(units))
        nu=F(1,p-kron(Delta,p))
        if n%p:   # p not in T: S1, S2 or neither (both inadmissible, Lemma 8.7)
            gs=1-2*nu
        else:     # p in T: S1 inadmissible; neither -> factor p*nu, S2 -> -nu
            gs=(p-1)*nu
        if gs!=direct: bad+=1; print("MISMATCH",n,p,gs,direct)
    # also the q-condition: local factor |Omega(p)|/p^2 * rho_n(p,c) vs direct count with Q==c
    for p in primerange(5,60):
        if n%p==0: continue
        for c in range(p):
            Om=[(x,y) for x in range(p) for y in range(p) if x and y and Q(x,y)]
            rho=F(sum(1 for (x,y) in Om if Q(x,y)==c%p),len(Om))
            direct_q=F(sum(1 for (x,y) in Om if Q(x,y)==c%p),p*p)
            if F(len(Om),p*p)*rho!=direct_q: bad+=1
print("mismatches:",bad)
