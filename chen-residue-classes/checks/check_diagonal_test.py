"""Certificate for the sixth-root elimination, diagonal inversion and local block counts."""
from fractions import Fraction as Q
from math import comb, gcd, prod
from itertools import product
from pathlib import Path
from runpy import run_path
prime_table = run_path(str(Path(__file__).resolve().parent / 'check_primitive.py'))['prime_table']


def determinant(matrix):
    a = [row[:] for row in matrix]
    sign = previous = 1
    for k in range(len(a)-1):
        pivot = next((j for j in range(k,len(a)) if a[j][k]), None)
        if pivot is None:
            return 0
        if k != pivot:
            a[k],a[pivot] = a[pivot],a[k]
            sign *= -1
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                numerator = a[i][j]*a[k][k]-a[i][k]*a[k][j]
                quotient,remainder = divmod(numerator,previous)
                assert remainder == 0
                a[i][j] = quotient
        previous = a[k][k]
    return sign*a[-1][-1]


def resultant(s):
    # Norm of (s-z)^6-1 in the basis of Z[z]/(z^6-1).
    c = [comb(6,j)*s**(6-j)*(-1)**j for j in range(6)]
    return determinant([[c[(i-j)%6] for j in range(6)] for i in range(6)])


def elimination():
    def closed(s):
        return s**6*(s**6-64)*(s**6-1)**2*(s**6+27)**2
    # Polynomials of degree at most 36; 37 exact evaluations suffice.
    for s in range(37):
        assert resultant(s) == closed(s)
    assert abs(closed(3)) == 2**10*3**12*5*7**5*13**2*19
    primes = [p for p,x in enumerate(prime_table(251)) if x and p>2]
    cases = 0
    for p in primes:
        roots = [x for x in range(1,p) if pow(x,6,p)==1]
        for a,b in product(roots,repeat=2):
            assert closed(a+b)%p==0
            if p>19:
                assert not ((a+3)%p==0 or pow(a+3,6,p)==1)
            cases += 1
    assert 12*(Q(".64")-Q(".4716")) > 2 >= 11*(Q(".64")-Q(".4716"))
    assert 992 < 19**2/(4*Q(".108")*Q(".842")) < 993
    n = 1048576
    # Verify the inverse on all toy anchors, independently of terminal primality.
    edges = 0
    for a,b in product((3*11,3*17,5*11,5*17),(7*19,7*23,13*19,13*23)):
        seen = set()
        for t in range(pow(a,-1,b)*2*n % b, n//a, b):
            u = a*t
            if not n//2 < u < 3*n//4:
                continue
            v = (2*n-u)//b
            d = t-v
            assert (2*n-a*d)%(a+b)==0 and (2*n-a*d)//(a+b)==v
            assert d not in seen
            seen.add(d)
            edges += 1
    return cases,edges


def blocks():
    primes = (5,7,11,13)
    w = prod(primes)
    units = [u for u in range(1,w) if gcd(u,w)==1]
    inverses = {u:pow(u,-1,w) for u in units}
    cells = 0
    for k in (2,4,6,12):
        for b in (1,w-1,17,23,37,71):
            joint = 0
            for u in units:
                v = b*inverses[u]%w
                joint += all(pow(u,k,p)!=1 or pow(v,k,p)!=1 for p in primes)
            expected = prod(p-1-(gcd(k,p-1) if pow(b,k,p)==1 else 0) for p in primes)
            assert joint == expected
            cells += 1
    return cells


if __name__=="__main__":
    cases,edges=elimination()
    print(f"37 exact resultant evaluations; {cases} ordered root-pair checks; {edges} diagonal inversions; {blocks()} full CRT cells.")
