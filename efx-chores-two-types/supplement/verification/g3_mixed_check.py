"""Check every item removal, including continuous ratio certificates."""
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path
from random import Random

from g3_mixed import construct

RNG=Random(19112026)
W=Path(__file__).resolve().parent


def interval(profile,bundles):
    a,b,h,x,y=profile
    if len(bundles)!=a+b:
        raise ValueError("wrong population")
    found=Counter(t for z in bundles for t in z)
    if found != Counter({0:h,1:x,2:y}):
        raise ValueError(("inventory",profile,found))
    lo,hi=Fraction(2),None
    for own_native,indices in ((1,range(a)),(2,range(a,a+b))):
        costs=[(z.count(own_native),len(z)-z.count(own_native)) for z in bundles]
        # Each distinct owned type gives the same inequality at every copy.
        # Compare with every distinct rival cost vector, including the owner.
        rivals=set(costs)
        for i in indices:
            u,v=costs[i]
            for t in set(bundles[i]):
                cu,cv=u-(t==own_native),v-(t!=own_native)
                for j,k in rivals:
                    d,e=cu-j,cv-k
                    if e==0 and d>0: raise ValueError(("empty interval",profile))
                    if e>0:
                        value=Fraction(-d,e)
                        hi=value if hi is None else min(hi,value)
                    if e<0: lo=max(lo,Fraction(-d,e))
    if hi is not None and lo>hi: raise ValueError(("inconsistent intervals",profile))
    return lo,hi


def point_check(profile,z,p,q):
    a,b,h,x,y=profile
    if len(z)!=a+b or Counter(t for v in z for t in v)!=Counter({0:h,1:x,2:y}):
        raise ValueError(("inventory",profile))
    for low,owners in ((1,range(a)),(2,range(a,a+b))):
        price=(p,q,p) if low==1 else (p,p,q)
        loads=[sum(price[t] for t in bundle) for bundle in z]
        floor=min(loads)
        for i in owners:
            if any(loads[i]-price[t]>floor for t in z[i]):
                raise ValueError(("EFX",profile,p,q,z))


def profiles(n,limit):
    for b in range(1,n//2+1):
        a=n-b
        for h in range(b+1,n):
            upper_y=(2 if h<=a else 3)*b
            for y in range(1,upper_y):
                for x in range(max(1,2*n+1-y-h),limit-y-h+1):
                    yield a,b,h,x,y


def continuous():
    count=certificates=0
    branches=Counter()
    for n in range(3,16):
        for params in profiles(n,4*n):
            m=sum(params[2:])
            left=Fraction(2)
            while True:
                # No possible right/left endpoint inside this short interval:
                # slopes are integer counts bounded in absolute value by m.
                probe=left+Fraction(1,left.denominator*(m+1))
                result=construct(*params,probe.numerator,probe.denominator)
                lo,hi=interval(params,result.bundles)
                if lo>left or (hi is not None and hi<probe):
                    raise ValueError(("coverage gap",params,left,probe,lo,hi))
                branches[result.route]+=1
                certificates+=1
                if hi is None: break
                left=hi
            count+=1
    return dict(profiles=count,intervals=certificates,n="3..15",m="2n < m <= 4n",
                coverage="complete closed interval [2,infinity) for each core",by_route=branches)


def gate():
    inputs=[p for n in range(3,8) for p in profiles(n,3*n)]
    # A reproducible grid of genuinely different cost ratios over each profile.
    # Include equality, discrete ties, near-integer ratios and a large tail.
    ratios=sorted({Fraction(t*13+d,13) for t in range(2,32) for d in range(13)})
    count=0
    for params in inputs:
        for r in ratios:
            z=construct(*params,r.numerator,r.denominator).bundles
            point_check(params,z,r.numerator,r.denominator)
            count+=1
    if count<100000: raise ValueError(("insufficient gate sample",count,len(inputs)))
    return dict(cases=count,multiplicity_profiles=len(inputs),distinct_ratios=len(ratios),
                n="3..7",m="2n < m <= 3n")


def stress():
    counts=Counter()
    for _ in range(12000):
        n=RNG.randint(10,100)
        b=RNG.randint(2,n//2); a=n-b
        h=RNG.randrange(b+1,n)
        y=RNG.randrange(1,(2 if h<=a else 3)*b)
        low=max(1,2*n+1-h-y)
        x=RNG.randint(low,low+RNG.choice((2*n,6*n)))
        p,q=RNG.choice(((2,1),(201,100),(5,2),(3,1),(399,100),(11,2),(127,1)))
        params=a,b,h,x,y
        cand=construct(*params,p,q)
        point_check(params,cand.bundles,p,q)
        counts[cand.route]+=1
    return dict(cases=sum(counts.values()),n="10..100",by_route=counts)


if __name__=="__main__":
    check=construct(5,2,5,9,1,3,1)
    result=dict(obstruction=dict(bundles=check.bundles,route=check.route,
                                 EFX_interval=list(map(str,interval((5,2,5,9,1),check.bundles)))),
                gate=gate(),continuous=continuous(),stress=stress(),
                generator_sha256=hashlib.sha256((W/"g3_mixed.py").read_bytes()).hexdigest(),
                result="pass")
    print(json.dumps(result,indent=2))
