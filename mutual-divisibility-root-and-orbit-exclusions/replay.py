from collections import defaultdict
from math import gcd, isqrt

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization (-O, -OO or PYTHONOPTIMIZE).")

def U(t, j):
    a, b = 0, 1
    for _ in range(j):
        a, b = b, t*b-a
    return a

def reps(N):
    r = defaultdict(set)
    for t in range(3,isqrt(N+1)+1):
        a,b=t,t*t-1
        j=2
        while b<=N:
            r[b].add((a,t,j))
            a,b=b,t*b-a
            j+=1
    return r

N=1500
R=reps(N)
checks=0
for n in range(2,N+1):
    A={a for a in range(1,n) if (a*a-1)%n==0 and (n*n-1)%a==0}
    roots={a for a in range(1,n) if (a*a-1)%n==0}
    actual={a for a,t,j in R[n]}
    assert A=={1,n-1}|actual
    assert len(actual)==len(R[n])
    assert len(A)<=1+len(roots)//2 or n==2
    assert all(not (n-a in A) for a in A-{1,n-1})
    for a,t,j in R[n]:
        assert U(t,j)==a and U(t,j+1)==n
        assert (a*a+n*n-1)//(a*n)==t
        assert gcd(a,n)==1
        checks+=1
assert sum(2 if n>=3 else 1 for n in range(2,N+1))+sum(map(len,R.values()))==sum(len({1,n-1}|{a for a,t,j in R[n]}) for n in range(2,N+1))
print('Direct A(n) and orbit counts through',N,':',checks,'nontrivial representations')

pairs=0
for l in range(3,41):
    for m in range(2,25):
        gm=U(l,m+1)
        vm=gm-U(l,m-1)
        assert U(l,2*m+1)+1==gm*vm
        assert gcd(gm,vm)==(1 if m%2==0 else l)
        if m%2==0:
            vh=U(l,m//2+1)-U(l,m//2-1) if m//2>=2 else l
            assert vm==vh*vh-2
            assert isqrt(vm)**2!=vm
        else:
            assert gm//l==U(l*l-2,(m+1)//2)
        a=U(l,m)-U(l,m-1)
        b=U(l,m+1)+U(l,m)
        assert U(l,2*m)+1==a*b and gcd(a,b)==1
        # Compute normalized Lehmer numbers by the parity recurrence.
        Rl,Q=l-2,-1
        x,y=0,1
        for j in range(2*m-1):
            x,y=y,(Rl*y if j%2 else y)-Q*x
        assert x==a
        if l%2==1 and m>=3:
            assert isqrt(a)**2!=a
        assert isqrt(U(l,2*m+1)+1)**2!=U(l,2*m+1)+1
        pairs+=1
print('Exact even/odd factorization, gcd and normalized Lehmer fixtures:',pairs)

N=100000
R=reps(N)
n2={n for n,rr in R.items() if any(i==2 for a,t,i in rr)}
n3={n for n,rr in R.items() if any(i==3 for a,t,i in rr)}
assert not(n2 & n3)
assert all(j%2==1 and l%2==0 for n in n2 for a,l,j in R[n] if j!=2)
nt=sum(map(len,R.values()))
union=sum(bool(rr) for rr in R.values())
mult=sum(len(rr)>=2 for rr in R.values())
print('Orbit-only calibration through',N,':',nt,'representations,',union,'distinct,',mult,'collisions')
print('Finite fixtures corroborate; imported theorems and symbolic proof give general scope.')
