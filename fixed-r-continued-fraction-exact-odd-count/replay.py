#!/usr/bin/env python3
# Exact rational interval certificate: independent numerical corroboration, not universal proof.
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization (-O, -OO or PYTHONOPTIMIZE).")

def root(r,N):
    # N*x*(r+x)=r
    a,b=F(0),F(1)
    for _ in range(90):
        c=(a+b)/2
        if N*c*(r+c)<r:a=c
        else:b=c
    assert N*a*(r+a)<r<=N*b*(r+b)
    return a,b

def check(r):
    N=40*r*r;m=r*r+2*r
    gl,gu=root(r,1);ll,lu=root(r,N)
    al,au=gl/r,gu/r
    bl,bu=1/(r+lu),1/(r+ll)
    dl,du=bl-au,bu-al
    assert 0<dl<du<1
    assert (m-1)*(1-gl)/r<1<m*dl
    assert (m-1)*dl*(N-1)>N*(1-dl)
    assert gl-lu>du
    count=0
    # Prefix matrix checks and strict bridge bounds, independently at selected endpoints and midpoint.
    for digits in [(),(1,),(N,),(1,N),(N,1,3),(3,2,1,N)]:
        a,b,c,d=1,0,0,1
        for k in digits:
            a,b,c,d=a+k*b,r*a+(k*r+1)*b,c+k*d,r*c+(k*r+1)*d
        assert a*d-b*c==1
        assert 0<=F(c,d)<1
        if digits:assert a<=b and c<d
        oo=F(r*c+a,r*d+b)
        assert 0<=oo<=1
        for eta in [F(c,d),oo]:
            for k in sorted({1,2,N//2,N-2,N-1}):
                Rlo=dl/(1-dl)*(k+1+au+eta)/(k+au+eta)
                Rhi=du/(1-du)*(k+1+al+eta)/(k+al+eta)
                Llo=(N-k-1+dl)*(k+bl+eta)/((1-dl)*(N+bu+eta))
                # At k=N-1 use the exact monotone ratio rather than a loose interval dependency.
                if k==N-1:Llo=dl/(1-dl)*(N-1+bl+eta)/(N+bl+eta)
                assert Rlo>=dl/(1-dl) and Rhi<1
                assert Llo>dl/(1-dl)*F(N-1,N)
                assert du/(1-du)*(k+bu+eta)/(k+1+bl+eta)<1
                count+=1
    if r>=2:assert gu+(1-gl)/r<1
    if r==2:
        x=F(33,50)
        assert F(2,3)>x>2/(3+al) and F(2,5)+F(2,7)>x>1/(2+al)+1/(4+al)
        assert x+1>2*gu
    if 3<=r<=5:
        x=F(71,100)
        assert 1/(1+F(1,r))>x>F(2,3)
        assert x>F(7,10) and x>1/(2+al)+1/(4+al)
        assert 1/(2+F(1,r))+1/(3+F(1,r))>x
        assert x+1>2*gu
    if r>=6:
        x=F(701,1000)
        assert 1/(1+F(1,r))>x>F(2,3)
        assert x>F(7,10)
        assert 1/(2+F(1,r))+1/(4+F(1,r))>x
        assert F(3,2)<x+1<2/(1+F(1,r))
    if r>=3:
        beta=F(1,r)
        assert 2*al>beta and 2*beta-al<1
        assert (1-al)/(1+al)<1/(1+beta)
        assert F(1,2)<F(1,2)+al/2< F(1,2)+beta/2<1
    if r>=5:
        assert (2-beta)*(2-gu)>2
        assert (1-3*al)/(1-al)<1/(1+beta)
        assert 2*al/(1-al)>beta and 2*beta/(1-beta)<1
        assert 2*al/(1+al)>beta
    return count

rs=list(range(1,31))+[50,100,1000,10000]
print("PASS:",len(rs),"fixed-r threshold, hull and obstruction fixtures;",sum(map(check,rs)),"strict directed-rational bridge checks")
