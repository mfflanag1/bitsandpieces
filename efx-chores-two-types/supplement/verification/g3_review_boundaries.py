"""Black-box adversarial check of the delivered solver on exact dispatch boundaries."""
from collections import Counter
from fractions import Fraction
import json
from g3_allocate import allocate


def classes():
    for a,b in ((2,2),(6,2),(6,5),(10,10),(13,2)):
        n=a+b
        for h in sorted({0,1,b-1,b,b+1,a-1,a,a+1,n-1} & set(range(n))):
            s=n-h
            for y in sorted({k+d for k in (1,b,s,2*b,3*b,b+s) for d in (-1,0,1)}):
                for x in sorted({k+d for k in (1,s,a,2*a,n-h,n+a-h,2*n-h-y,
                                               s+a,s+n,s+3*n) for d in (-1,0,1)}):
                    if x>=0 and y>=0:
                        yield a,b,h,x,y


def check(a,b,H,x,y,D,r):
    z=allocate(a,b,H,x,y,D,r)
    if len(z)!=a+b or [sum(row.count(k) for row in z) for k in range(4)]!=[H,x,y,D]:
        raise ValueError(("partition",a,b,H,x,y,D,r,z))
    # For each real bundle deletion, classify remaining and competing chores
    # into low/high counts, then compare their affine cost difference exactly.
    for own,start,end in ((1,0,a),(2,a,a+b)):
        counts=[(len(row),sum(t not in (own,3) for t in row)) for row in z]
        # At ratio p/q: value = size + (p/q-1)*expensive_count.
        q=r.denominator
        delta=r.numerator-q
        floor=min(size*q+high*delta for size,high in counts)
        for i in range(start,end):
            size,high=counts[i]
            for t in set(z[i]):
                diff=(size-1)*q+(high-int(t not in (own,3)))*delta-floor
                if diff>0:
                    raise ValueError(("strict EFX violation",a,b,H,x,y,D,str(r),i,t,z))


def run():
    tiny=Fraction(1,2**80)
    ratios=[z+d for z in (Fraction(2),Fraction(3),Fraction(7,2),Fraction(6))
            for d in (-tiny,Fraction(0),tiny)]
    cases=0
    profiles=0
    for a,b,h,x,y in classes():
        profiles+=1
        for i,r in enumerate(ratios):
            # Restore costly rounds and universal cheap items, and test row order.
            H=h+((i+profiles)%3)*(a+b)
            D=(profiles+i)%5
            if (i+profiles)%2: check(b,a,H,y,x,D,r)
            else: check(a,b,H,x,y,D,r)
            cases+=1
    return dict(cases=cases,core_profiles=profiles,ratios=[str(r) for r in ratios],
                result="all complete allocations passed every deletion check")


if __name__=="__main__":
    print(json.dumps(run(),indent=2))
