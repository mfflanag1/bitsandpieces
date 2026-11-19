"""Replay the constructive reductions on distinct labelled-by-count test inputs."""
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import json
import subprocess
import sys

W=Path(__file__).resolve().parent


def totals(bundles, native, p, q):
    return [len(v)*p-v.count(native)*(p-q)-v.count(3)*(p-q) for v in bundles]


def efx(bundles,a,p,q):
    # All individual removals, each against the cheapest target under this row.
    for native,owners in ((1,range(a)),(2,range(a,len(bundles)))):
        cost=totals(bundles,native,p,q)
        best=min(cost)
        for i in owners:
            for item in bundles[i]:
                if cost[i]-(q if item in (native,3) else p)>best:
                    return False
    return True


def small(a,b,x,y,p,q):
    # Aziz et al. 5.1 with x <= a; types 1 and 2 are the two private columns.
    n=a+b
    k,rem=divmod(y,n)
    z=[[2]*k for _ in range(n)]
    if rem<=b:
        for i in range(a,a+rem): z[i].append(2)
        for i in range(x): z[i].append(1)
        return z
    short=n-rem
    for i in range(short,n): z[i].append(2)
    take=min(x,short*(p//q+1))
    for j in range(take): z[j%short].append(1)
    for i in range(short,short+x-take): z[i].append(1)
    return z


def y_tail(a,b,x,y,p,q):
    # In the large-x branch callers have y>b. The initial round count may be
    # zero. At p/q>=2 strong native preferences exclude Section 5.3.2 case 2.3.
    if x<=a:
        return small(a,b,x,y,p,q)
    n=a+b
    k,rem=divmod(y-b,n)
    z=[[2]*(k+(i>=a)) for i in range(n)]
    if rem>=b:
        for i in range(n-rem,n): z[i].append(2)
        for i in range(n-rem): z[i].append(1)
        x-=n-rem
    else:
        for i in range(n-rem,n): z[i].append(2)
        if x<=2*a:
            for j in range(x): z[j%a].append(1)
            return z
        for i in range(a): z[i].append(1)
        x-=a
    while x:
        if x>=b:
            trial=[v if i<a else v+[1] for i,v in enumerate(z)]
            if efx(trial,a,p,q):
                z=trial
                x-=b
                continue
        costs=totals(z,1,p,q)
        i=min(range(a),key=costs.__getitem__)
        if costs[i]!=min(costs):
            raise ValueError("Aziz Rule 2 unavailable")
        z[i].append(1)
        x-=1
    return z


def recolor(z, owners, old, h):
    for i in owners:
        for j,item in enumerate(z[i]):
            if h and item==old:
                z[i][j]=0
                h-=1
    if h:
        raise ValueError("insufficient high-owned slots")
    return z


def representatives(n, a, owners, h, x, y):
    z=[[] for _ in range(n)]
    for t,i in zip([0]*h+[1]*x+[2]*y,owners):
        z[int(i)].append(t)
    return z


def run(binary):
    pool=defaultdict(list)
    for line in (W/"g3_kernel_witnesses.tsv").read_text().splitlines():
        *param,owners=line.split()
        pool[tuple(map(int,param))].append(owners)
    counts=Counter()
    with subprocess.Popen([binary],stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                          text=True,bufsize=1) as proc:
        @lru_cache(None)
        def core(a,b,h,x,y,p,q):
            n=a+b
            if h and a*((h+y-b)//n)>=h:
                z=recolor(y_tail(a,b,x,y+h,p,q),range(a),2,h)
                return "large_y",z
            baseline=a*max(1,((y+b-1)//b)//2) if y>=b else 0
            if h and b*((x+h-baseline)//n)>=h:
                if y<b:
                    rev=small(b,a,y,x+h,p,q)
                    z=[[3-t for t in v] for v in rev[b:]+rev[:b]]
                else:
                    k,xrem=divmod(x+h-baseline,n)
                    xrem+=baseline
                    z=[[1]*(k+xrem//a+(i<xrem%a)) for i in range(a)]
                    z+=[[1]*k+[2]*(y//b+(i<y%b)) for i in range(b)]
                return "large_x",recolor(z,range(a,n),1,h)
            for owners in pool.get((a,b,h,x,y),[]):
                z=representatives(n,a,owners,h,x,y)
                if efx(z,a,p,q): return "finite_kernel",z
            if a+b>=5 and b>=2 and min(h,x,y)>0 and h+x+y>2*n:
                raise ValueError(("mandatory kernel row missing",a,b,h,x,y))
            if not h+x+y: return "boundary",[[] for _ in range(n)]
            print(a,b,h,x,y,p,q,file=proc.stdin,flush=True)
            owners=proc.stdout.readline().strip()
            if len(owners)!=h+x+y or not owners.isdigit(): raise ValueError(("boundary",owners))
            return "boundary",representatives(n,a,owners,h,x,y)

        def check(a,b,H,x,y,d,p,q):
            n=a+b
            rounds,h=divmod(H,n)
            route,v=core(a,b,h,x,y,p,q)
            z=[row+[0]*rounds for row in v]
            for _ in range(d):
                ca=totals(z,1,p,q)
                cb=totals(z,2,p,q)
                ia=min(range(a),key=ca.__getitem__)
                ib=min(range(a,n),key=cb.__getitem__)
                if ca[ia]==min(ca): chosen=ia
                elif cb[ib]==min(cb): chosen=ib
                else:
                    # Both groups strictly prefer a bundle in the other group.
                    i=cb.index(min(cb)); j=ca.index(min(ca))
                    z[i],z[j]=z[j],z[i]
                    chosen=i
                z[chosen].append(3)
            found=Counter(t for row in z for t in row)
            if [found[t] for t in range(4)]!=[H,x,y,d] or not efx(z,a,p,q):
                raise ValueError((route,a,b,H,x,y,d,p,q,z))
            return route

        for n in range(2,8):
            for b in range(1,n//2+1):
                a=n-b
                for m in range(1,3*n+1):
                    for H in range(m+1):
                        for x in range(m-H+1):
                            for y in range(m-H-x+1):
                                d=m-H-x-y
                                for p,q in ((5,2),(13,1)):
                                    counts[check(a,b,H,x,y,d,p,q)]+=1
        extended=Counter()
        for n in (5,7,9):
            for b in range(1,n//2+1):
                for h in range(1,n):
                    for x,y in ((0,4*n),(n+1,4*n),(6*n*n,0),(6*n*n,b),
                                (6*n*n,2*n+1),(n*n,n*n)):
                        for p,q in ((2,1),(25,12),(97,1)):
                            extended[check(n-b,b,h+2*n,x,y,2,p,q)]+=1
        proc.stdin.close()
        if proc.wait()!=0: raise ValueError("packer failed")
    return dict(finite_grid=dict(n=[2,7],m="1..3n",ratios=["5/2","13"],
                                 cases=sum(counts.values()),by_route=counts),
                extended_tail_cases=dict(total=sum(extended.values()),by_route=extended),
                result="all exact EFX and inventory checks passed")


if __name__=="__main__":
    print(json.dumps(run(sys.argv[1]),indent=2))
