"""Full solver acceptance checks independent of the construction's cost helpers."""
from collections import Counter
from fractions import Fraction
import json
from random import Random

from g3_allocate import allocate


def verify(a,b,H,x,y,D,p,q):
    z=allocate(a,b,H,x,y,D,Fraction(p,q))
    if len(z)!=a+b or Counter(t for group in z for t in group)!=Counter({0:H,1:x,2:y,3:D}):
        raise ValueError(("inventory",a,b,H,x,y,D,p,q,z))
    for owners,prices in ((range(a),(p,q,p,q)),(range(a,a+b),(p,p,q,q))):
        loads=[sum(prices[t] for t in row) for row in z]
        for i in owners:
            for t in set(z[i]):
                if loads[i]-prices[t]>min(loads):
                    raise ValueError(("EFX",a,b,H,x,y,D,p,q,z))


def run():
    grid=0
    for n in range(2,8):
        for b in range(1,n//2+1):
            for H in range(3*n+1):
                for x in range(3*n-H+1):
                    for y in range(3*n-H-x+1):
                        for D in range(3*n-H-x-y+1):
                            for p,q in ((3,2),(2,1),(5,2),(13,1)):
                                verify(n-b,b,H,x,y,D,p,q)
                                grid+=1
    rng=Random(110819)
    for _ in range(8000):
        n=rng.randint(2,75)
        a=rng.randint(1,n-1)
        args=[rng.randint(0,4*n),rng.randint(0,4*n),rng.randint(0,4*n),rng.randint(0,2*n)]
        p,q=rng.choice(((1,1),(199,100),(201,100),(3,1),(19,4),(253,1)))
        verify(a,n-a,*args,p,q)
    for n in range(1,41):
        for a,b in ((n,0),(0,n)):
            for p,q in ((1,1),(7,3),(19,1)):
                verify(a,b,n+1,2*n+3,n-1,n//2,p,q)
    return dict(single_row_cases=240,complete_four_column_grid=grid,n="2..7",m="0..3n",
                ratios=["3/2","2","5/2","13"],random_cases=8000,random_n="2..75",
                random_seed=110819,result="all inventories and EFX deletions passed")


if __name__=="__main__":
    print(json.dumps(run(),indent=2))
