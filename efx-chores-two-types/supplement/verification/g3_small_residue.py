"""Independent implementation of the extra constructions for h <= b."""
import json
from collections import Counter
from random import Random

from g3_stress import efx, recolor, y_tail


def construct(a,b,h,x,y,p,q):
    n=a+b
    if not (0<h<=b<=a and p>=2*q):
        raise ValueError("outside hypotheses")
    if y>=2*b:
        return "Y slots",recolor(y_tail(a,b,x,y+h,p,q),range(a),2,h)
    if h+x+y<=2*n:
        return "KMS",None
    if y<b or x>=n+a-h:
        return "X tail",None
    if x>=2*a:
        z=[[1]*(x//a+(i<x%a)) for i in range(a)]+[[] for _ in range(b)]
        load=[0]*b
        for t,num,cost in ((0,h,p),(2,y,q)):
            for _ in range(num):
                i=min(range(b),key=load.__getitem__)
                z[a+i].append(t)
                load[i]+=cost
        return "H and Y to B",z
    if y>=n-h:
        x0=x-(n-h)
        y0=y-(n-h)
        if not (0<=x0<=a and 0<=y0<=b):
            raise ValueError("residual exceeds one private per agent")
        z=[[1] if i<x0 else [] for i in range(a)]
        z+=[[2] if i<y0 else [] for i in range(b)]
        order=sorted(range(n),key=lambda i:-len(z[i]))
        for j,i in enumerate(order):
            z[i].extend([0] if j<h else [1,2])
        return "H or pair",z
    cap_a=a-(x+2)//3
    cap_b=b-(y+2)//3
    ha=min(cap_a,h)
    hb=h-ha
    if min(cap_a,cap_b)<0 or hb>cap_b:
        raise ValueError("singleton capacity")
    z=[]
    for k,c,v,t in ((a,ha,x,1),(b,hb,y,2)):
        z.extend([[0] for _ in range(c)])
        z.extend([[t]*(v//(k-c)+(i<v%(k-c))) for i in range(k-c)])
    return "singleton H",z


def run():
    rng=Random(20261119)
    count=Counter()
    for n in range(4,61):
        for _ in range(800):
            b=rng.randint(2,n//2)
            a=n-b
            h=rng.randint(1,b)
            x=rng.randint(0,n+a)
            y=rng.randint(0,2*b+1)
            p,q=rng.choice([(2,1),(201,100),(7,2),(150,1)])
            route,z=construct(a,b,h,x,y,p,q)
            count[route]+=1
            if z is not None:
                totals=Counter(t for group in z for t in group)
                if [totals[t] for t in (0,1,2)] != [h,x,y] or not efx(z,a,p,q):
                    raise ValueError((route,a,b,h,x,y,p,q,z))
            elif route=="X tail":
                baseline=a if y>=b else 0
                if b*((x+h-baseline)//n)<h:
                    raise ValueError("X tail predicate failed")
    for mandatory in ("H and Y to B","H or pair","singleton H"):
        if not count[mandatory]: raise ValueError(("unexercised",mandatory))
    return dict(seed=20261119,agents="4..60",cases=sum(count.values()),by_route=count,
                result="every constructed allocation passed; prior-result branches counted separately")


if __name__=="__main__":
    print(json.dumps(run(),indent=2))
