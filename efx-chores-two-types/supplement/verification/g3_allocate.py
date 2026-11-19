"""Full constructive solver for two positive common-palette rows, with exact rational input."""
import argparse
import json
from fractions import Fraction

from g3_mixed import balance, construct
from g3_small_residue import construct as small_residue
from g3_stress import recolor, small, totals, y_tail


def pick(items,native,p,q):
    t=min((k for k,v in enumerate(items) if v),key=lambda k:q if k in (native,3) else p)
    items[t]-=1
    return t


def insert_minimum(z,a,item,p,q):
    # Each observer values this item as weakly cheapest among current items.
    ca=totals(z,1,p,q)
    cb=totals(z,2,p,q)
    ia=min(range(a),key=ca.__getitem__)
    ib=min(range(a,len(z)),key=cb.__getitem__)
    if ca[ia]==min(ca):
        target=ia
    elif cb[ib]==min(cb):
        target=ib
    else:
        i,j=cb.index(min(cb)),ca.index(min(ca))
        z[i],z[j]=z[j],z[i]
        target=i
    z[target].append(item)


def at_most_two_rounds(a,b,h,x,y,p,q):
    n=a+b
    items=[h,x,y]
    m=sum(items)
    if m<=n:
        listing=[t for t,v in enumerate(items) for _ in range(v)]
        return [[listing[i]] if i<m else [] for i in range(n)]
    held=[0]*(m-n)
    for i in reversed(range(m-n)):
        held[i]=pick(items,1 if i<a else 2,p,q)
    z=[[t] for t,v in enumerate(items) for _ in range(v)]
    for i,t in enumerate(held):
        costs=totals(z,1 if i<a else 2,p,q)
        j=costs.index(min(costs))
        # KMS matching swap: the current i has a singleton, which the previous
        # owner of the selected pile can always take.
        z[i],z[j]=z[j],z[i]
        z[i].append(t)
    return z


def x_tail(a,b,h,x,y,p,q):
    n=a+b
    if y<b:
        reverse=small(b,a,y,x+h,p,q)
        z=[[3-t for t in v] for v in reverse[b:]+reverse[:b]]
    else:
        # This branch is reached in the small-h proof with b<=y<2b.
        k,d=divmod(x+h-a,n)
        z=[[1]*(k+c) for c in balance(d+a,a)]
        z+=[[1]*k+[2]*c for c in balance(y,b)]
    return recolor(z,range(a,n),1,h)


def core(a,b,h,x,y,p,q):
    n=a+b
    if h+x+y<=2*n:
        return at_most_two_rounds(a,b,h,x,y,p,q)
    if min(x,y)==0:
        z=[[0]*c for c in balance(h,n)]
        for _ in range(x+y): insert_minimum(z,a,1 if x else 2,p,q)
        return z
    if h==0:
        if y<=b:
            reverse=small(b,a,y,x,p,q)
            return [[3-t for t in v] for v in reverse[b:]+reverse[:b]]
        return y_tail(a,b,x,y,p,q)
    if y>=(1+(h+a-1)//a)*b:
        return recolor(y_tail(a,b,x,y+h,p,q),range(a),2,h)
    if h<=b:
        route,z=small_residue(a,b,h,x,y,p,q)
        if route=="X tail": return x_tail(a,b,h,x,y,p,q)
        if z is None: raise RuntimeError("unexpected boundary dispatch")
        return z
    return construct(a,b,h,x,y,p,q).bundles


def allocate(a,b,H,x,y,D,r):
    """Return A bundles followed by B bundles. Types 0,1,2,3 mean H,X,Y,D."""
    if min(a,b,H,x,y,D)<0 or a+b==0 or r<1:
        raise ValueError("at least one agent, nonnegative counts and ratio >=1 required")
    if min(a,b)==0:
        native=1 if a else 2
        n=a+b
        z=[[] for _ in range(n)]
        load=[0]*n
        items=[H,x,y,D]
        for t in (0,3-native,native,3):
            cost=r.denominator if t in (native,3) else r.numerator
            for _ in range(items[t]):
                i=min(range(n),key=load.__getitem__)
                z[i].append(t)
                load[i]+=cost
        return z
    if a<b:
        z=allocate(b,a,H,y,x,D,r)
        return [[3-t if t in (1,2) else t for t in row] for row in z[b:]+z[:b]]
    p,q=r.numerator,r.denominator
    n=a+b
    if p<=2*q:
        items=[H,x,y,D]
        k,s=divmod(sum(items),n)
        z=[[] for _ in range(n)]
        for i in reversed(range(s)): z[i].append(pick(items,1 if i<a else 2,p,q))
        for _ in range(k):
            for i in range(n): z[i].append(pick(items,1 if i<a else 2,p,q))
        return z
    rounds,h=divmod(H,n)
    z=core(a,b,h,x,y,p,q)
    for row in z: row.extend([0]*rounds)
    for _ in range(D): insert_minimum(z,a,3,p,q)
    return z


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for name in ("a","b","H","x","y","D"): cli.add_argument(name,type=int)
    cli.add_argument("ratio",type=Fraction)
    args=cli.parse_args()
    z=allocate(args.a,args.b,args.H,args.x,args.y,args.D,args.ratio)
    print(json.dumps([[("H","X","Y","D")[t] for t in row] for row in z]))
