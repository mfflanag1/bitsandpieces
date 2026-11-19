"""Construct in the Gate 3 residual core. Chores 0,1,2 mean H,X,Y."""
from dataclasses import dataclass


@dataclass
class Allocation:
    route: str
    bundles: list


def balance(items, count):
    if items<0 or count<0:
        raise ValueError("negative inventory")
    if count==0:
        if items: raise ValueError("no recipients")
        return []
    k,d=divmod(items,count)
    return [k+(i<d) for i in range(count)]


def fill(sizes, total):
    """Assign 0..capacity at each slot until total is exhausted."""
    if total < 0 or any(c < 0 for c in sizes):
        raise ValueError("negative slot budget")
    out=[]
    for capacity in sizes:
        used=min(capacity,total)
        out.append(used)
        total-=used
    if total: raise ValueError("insufficient capacity")
    return out


def sparse_seed(g,j,h,rich,small,p,q):
    # Row of g agents counts H or small at p, rich at q. The other j can
    # choose bundles after their cheap items have been marked.
    n=g+j
    seed=h+small
    piles=[[0] if i<seed else [] for i in range(n)]
    loads=[p if i<seed else 0 for i in range(n)]
    for _ in range(rich):
        i=min(range(n),key=loads.__getitem__)
        piles[i].append(1)
        loads[i]+=q
    seeded=sorted(range(seed),key=lambda i:len(piles[i]))
    selected=set(seeded[:j])
    cutoff=len(piles[seeded[j-1]])
    marks=[i for i in seeded if len(piles[i])>=cutoff]
    if len(marks)<small: raise ValueError("mark capacity")
    for i in marks[:small]: piles[i][0]=2
    return Allocation("marked seed",[v for i,v in enumerate(piles) if i not in selected]
                                  +[v for i,v in enumerate(piles) if i in selected])


def frame(g,j,s,owned):
    n=g+j
    # Strong-one native residual. Compressed H goes to the larger residuals.
    order=sorted(range(n),key=lambda i:-len(owned[i]))
    for k,i in enumerate(order):
        owned[i].extend([0] if k<n-s else [1,2])
    return owned


def one_each(g,j,s,L,V):
    return frame(g,j,s,[[1]*(i<L) for i in range(g)]+[[2]*(i<V) for i in range(j)])


def native_floor(g,j,s,L,V):
    h=g+j-s
    # Rich-row residuals exceed g, so fill its H seats first.
    hr=min(g,h)
    hs=h-hr
    groups=[]
    for t,k,c,v in ((1,g,hr,L),(2,j,hs,V)):
        extras=fill([1]*k,v-c)
        groups += [([0,t] if i<c else [1,2])+[t]*extras[i] for i in range(k)]
    return groups


def rich_h(g,j,s,L,V):
    # Every rich-row agent takes H. Place V native small-row items first;
    # foreign rich-row items can occupy the remaining H seats in that row.
    d=j-s-V
    foreign=min(L-g,d)
    z=[[0]+[1]*count for count in balance(L-foreign,g)]
    z+=[[0,2] for _ in range(V)]+[[0,1] for _ in range(foreign)]
    z+=[[0] for _ in range(d-foreign)]+[[1,2] for _ in range(s)]
    return z


def excess(g,j,s,L,V):
    e=L-2*g
    neutral=j-s-e
    z=[[0,1,1] for _ in range(g)]+[[0,1] for _ in range(e)]
    extras=fill([1]*(neutral+s),V-neutral)
    z += [([0,2] if i<neutral else [1,2])+[2]*t for i,t in enumerate(extras)]
    return z


def one_rich(g,j,s,L,V):
    rounds,L=divmod(L,g+j)
    if L<=g:
        name="one per native"
        z=one_each(g,j,s,L,V)
    elif V+s>=j and L<=2*g:
        name="native floor"
        z=native_floor(g,j,s,L,V)
    elif V+s<j and L<=2*g+j-s-V:
        name="mixed H"
        z=rich_h(g,j,s,L,V)
    else:
        name="excess to foreign H"
        z=excess(g,j,s,L,V)
    for row in z: row.extend([1]*rounds)
    return Allocation(name,z)


def swap(result,first):
    return Allocation(result.route+" (swapped)",
                      [[0 if t==0 else 3-t for t in row]
                       for row in result.bundles[first:]+result.bundles[:first]])


def construct(a,b,h,x,y,p,q):
    """a>=b, b<h<n, r=p/q>=2, x,y>0, h+x+y>2n, y<(1+ceil(h/a))*b."""
    n=a+b
    if not (a>=b>=1 and b<h<n and x*y>0 and p>=2*q>0 and h+x+y>2*n
            and y<(1+((h+a-1)//a))*b):
        raise ValueError("outside residual theorem")
    s=n-h
    if y<=s:
        return sparse_seed(a,b,h,x,y,p,q)
    if x<=s and h>=a:
        return swap(sparse_seed(b,a,h,y,x,p,q),b)
    U,V=x-s,y-s
    if min(U,V)<0: raise ValueError("negative pair residual")
    if U>=a and V>=b:
        rounds,delta=divmod(U-a,n)
        z=[[1]*k for k in balance(a+delta,a)]+[[2]*k for k in balance(V,b)]
        z=frame(a,b,s,z)
        for row in z: row.extend([1]*rounds)
        return Allocation("two positive native floors",z)
    if V<b:
        return one_rich(a,b,s,U,V)
    return swap(one_rich(b,a,s,V,U),b)
