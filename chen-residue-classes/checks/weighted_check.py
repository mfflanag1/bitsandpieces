"""Directed brackets for the linear sieve and weighted conditional semiprime census."""
from fractions import Fraction as Q
from math import ceil, floor

A=Q(94,1000)
B=Q(353,1000)
GAMMA=Q(327,1000)
TICKS=10**12


def logs(x):
    assert x>=1
    z=(x-1)/(x+1)
    s=2*sum(z**(2*j+1)/(2*j+1) for j in range(18))
    return s,s+2*z**37/(37*(1-z*z))


def sieve(n):
    # U=sF/(2exp(gamma_E)), V=sf/(2exp(gamma_E)); both are nondecreasing.
    hi_u=[TICKS]*(6*n+1);lo_u=hi_u[:]
    hi_v=[0]*(6*n+1);lo_v=hi_v[:]
    for i in range(2*n,6*n):
        lo_v[i+1]=lo_v[i]+lo_u[i-n]//(i+1-n)
        hi_v[i+1]=hi_v[i]+(hi_u[i+1-n]+i-n-1)//(i-n)
        if i>=3*n:
            lo_u[i+1]=lo_u[i]+lo_v[i-n]//(i+1-n)
            hi_u[i+1]=hi_u[i]+(hi_v[i+1-n]+i-n-1)//(i-n)
    return lo_v,hi_u


def integrate(f, left, right, direction, cells=4000):
    step=(right-left)/cells
    return Q(direction*sum(floor(direction*TICKS*step*f(left+i*step,left+(i+1)*step))
                           for i in range(cells)),TICKS)


def verify(a=A,b=B,g=GAMMA):
    assert 4*b+a>1 and Q(1,3)<b and b< Q(1,2) and a<1-2*b
    ticks=10000
    vlo,uhi=sieve(ticks)
    dlo,dhi=logs((1-g)/g)
    base=4*dlo*Q(vlo[floor(ticks/(2*a))],TICKS)
    def marked_upper(l,r):
        cur=ceil(ticks*(Q(1,2)-l)/a)
        return dhi*Q(uhi[cur],TICKS)/min(l*(Q(1,2)-l),r*(Q(1,2)-r))
    def pair_lower(l,r):
        return logs((1-r-a)/a)[0] / max(Q(1,4) if l<=Q(1,2)<=r else 0,l*(1-l),r*(1-r))
    def pair_upper(l,r):
        return logs((1-l-a)/a)[1] / min(l*(1-l),r*(1-r))
    # Residual triple after combining the exact C3 and single-mark slices.
    small_gain=Q(2,3)*integrate(pair_lower,a,b,1)
    big_loss=Q(4,3)*integrate(pair_upper,b,1-2*a,-1)
    marked=integrate(marked_upper,a,b,-1)
    triangle=(3*b-1)**2/(6*b*b*(1-2*b))
    ans=base+small_gain-big_loss-marked-triangle
    print('a,b,gamma:',a,b,g)
    for name,y,direction in [('forward',base,1),('small gain',small_gain,1),('big loss',big_loss,-1),
                             ('marker cost',marked,-1),('three-small cost',triangle,-1),('net',ans,1)]:
        print(name,direction*floor(direction*10**6*y),'millionths')
    assert ans>Q(1,1000)


if __name__=='__main__':
    verify()
