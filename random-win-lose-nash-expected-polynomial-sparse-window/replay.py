"""Small exact corroboration, not a general solver or runtime experiment."""
from fractions import Fraction as F
from math import factorial, comb
from itertools import combinations, product
from collections import Counter

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization (-O, -OO or PYTHONOPTIMIZE).")

# Positive Taylor sums and rigorous ratio-tail upper bound for exp(x).
def exp_bounds(x, N=24):
    assert x>=0 and x<N+2
    s=term=F(1)
    for j in range(1,N+1):
        term*=x/j
        s+=term
    first=term*x/(N+1)
    return s,s+first/(1-x/(N+2))

def negexp_bounds(x):
    lo,hi=exp_bounds(x)
    return 1/hi,1/lo

phi_hi=F(1619,1000); invphi_hi=F(619,1000); kaplo=F(381,1000)
assert (2*phi_hi-1)**2>5 and phi_hi-1==invphi_hi
c0=F(51,50); c1=F(21,20)
l0,h0=negexp_bounds(c0); l1,h1=negexp_bounds(c1)
assert 1-h0>F(639,1000) and 1-l0<F(640,1000)
assert 1-h1>F(650,1000) and 1-l1<F(651,1000)
assert negexp_bounds(c0/F(639,1000))[0]>F(202,1000)
assert negexp_bounds(c1/F(650,1000))[0]>F(198,1000)
assert c0/F(640,1000)>F(159,100)
f0=phi_hi**2*F(640,1000)**2*(1-kaplo*F(202,1000))
dlo=kaplo*F(198,1000)*F(159,100)/(1-kaplo*F(198,1000))
assert dlo>F(129,1000) and negexp_bounds(F(129,1000))[1]<F(88,100)
umax=invphi_hi*F(88,100)/F(639,1000)
assert umax<F(853,1000)
f2=phi_hi**2*F(651,1000)**2*(1-kaplo*F(198,1000))*(1-F(147,1000)*F(198,1000))
assert f0<1 and f2<1
print("Rational endpoint bounds F0 <=",f0,"; F2 <=",f2)

# Elementary supplemental b(.85)<.384 certificate (positive interval arithmetic).
c=F(85,100)
ql,qh=negexp_bounds(c)
tl,th=1-qh,1-ql
bhi=th*(th+qh*negexp_bounds(c/th)[1])
assert bhi<F(384,1000)
print("Pure-first bound b(0.85)<384/1000")

# Exact finite branch event on all 2x2 and 3x3 binary bimatrix games.
# The rational g substitutes for phi, which can only enlarge the fallback base.
g=phi_hi
kappa=1-1/g
def masks(n):
    for bits in range(1<<(n*n)):
        rows=tuple((bits>>(i*n))&((1<<n)-1) for i in range(n))
        cols=tuple(sum(((rows[i]>>j)&1)<<i for i in range(n)) for j in range(n))
        yield rows,cols,bits.bit_count()
for n in (2,3):
    allm=list(masks(n))
    table=Counter()
    for ar,ac,ae in allm:
        if 0 in ac:continue
        keep=tuple(i for i in range(n) if ar[i])
        h=len(keep);z=n-h
        for br,bc,be in allm:
            if any(not br[i] for i in keep):continue
            used=0
            for i in keep:used|=br[i]
            W=n-used.bit_count()
            table[ae+be,z,W]+=1
    for p in (F(1,4),F(2,5),F(3,5)):
        q=(1-p)**n;t=1-q;a=1-p/t
        lhs=sum(cnt*p**e*(1-p)**(2*n*n-e)*g**(2*n-z-W) for (e,z,W),cnt in table.items())
        rhs=(g*g*t*max(t,1/g)*(1-kappa*a**n))**n
        assert lhs<=rhs
    print("Exact finite branch-weight bound: size",n,";",sum(table.values()),"eligible labeled pairs; 3 probabilities")

# Check conditional-column NA product on all h-row configurations for n<=3.
for n in (2,3):
    for h in range(1,n+1):
        for p in (F(1,4),F(2,5),F(3,5)):
            t=1-(1-p)**n;a=1-p/t
            total=F(0)
            for rows in product(range(1,1<<n),repeat=h):
                u=0;e=0
                for r in rows:u|=r;e+=r.bit_count()
                W=n-u.bit_count()
                total+=p**e*(1-p)**(n*h-e)/t**h/g**W
            assert total<=(1-kappa*a**h)**n
print("Conditional nonempty-row NA mgf: 15 exact instances")

# Rational polytope fixture: all original vertices represented by simple perturb bases.
def solve(M,b):
    n=len(M);a=[list(map(F,row))+[F(x)] for row,x in zip(M,b)]
    for k in range(n):
        i=next((i for i in range(k,n) if a[i][k]),None)
        if i is None:return None
        a[k],a[i]=a[i],a[k]
        u=a[k][k];a[k]=[x/u for x in a[k]]
        for i in range(n):
            if i==k:continue
            u=a[i][k]
            a[i]=[x-u*y for x,y in zip(a[i],a[k])]
    return tuple(row[-1] for row in a)

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def enumerate_bases(M,b):
    m=len(M[0]);f=len(M);out={}
    for I in combinations(range(f),m):
        x=solve([M[i] for i in I],[b[i] for i in I])
        if x is not None and all(dot(row,x)<=r for row,r in zip(M,b)):
            out[I]=x
    return out

fixtures=[[[1,1],[1,1]],[[2,1],[1,2]],[[1,1,2],[2,1,1]],
          [[1,1],[2,1],[1,2]],[[2,2,1],[1,1,2],[1,1,2]],
          [[2,1,1,2],[1,2,1,2],[2,2,2,1]]]
checks=0
for B in fixtures:
    m,k=len(B),len(B[0]);f=m+k
    M=[[-int(i==j) for j in range(m)] for i in range(m)]+[list(col) for col in zip(*B)]
    b=[0]*m+[1]*k
    U=max(2,max(abs(x) for row in M for x in row));H=factorial(m+1)*(U+1)**(m+1)
    e=F(1,2*(f+1)*H+1)
    bb=[F(x)+e**(j+1) for j,x in enumerate(b)]
    old=enumerate_bases(M,b);new=enumerate_bases(M,bb)
    assert len(set(new.values()))==len(new)
    originals=set(old.values())
    assert {solve([M[i] for i in I],[b[i] for i in I]) for I in new}==originals
    todo=[next(iter(new))];seen=set(todo)
    while todo:
        I=todo.pop()
        for J in new:
            if J not in seen and len(set(I)&set(J))==m-1:
                seen.add(J);todo.append(J)
    assert len(seen)==len(new)
    checks+=len(new)
print("Perturbation/coverage/connectivity:",len(fixtures),"rectangular fixtures,",checks,"simple vertices")
print("Finite fixtures corroborate; proof supplies general complexity and expectation bounds.")
