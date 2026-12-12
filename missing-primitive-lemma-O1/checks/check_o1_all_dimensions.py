from functools import lru_cache
from itertools import permutations
from fractions import Fraction

def cofactor(t, n, j, v):
    return sum(((t >> ((i & ((1<<j)-1)) | (v<<j) | ((i>>j)<<(j+1)))) & 1) << i
               for i in range(1<<(n-1)))

def constant(t, n):
    return t == 0 or t == (1 << (1<<n)) - 1

@lru_cache(None)
def dt(t, n):
    if constant(t,n): return 0
    return min(1+sum(dt(cofactor(t,n,j,v),n-1) for v in (0,1)) for j in range(n))

def obdd(t,n,order):
    nodes={}
    def rec(t,live,order):
        if constant(t, len(live)): return int(t != 0)
        k=order[0]; j=live.index(k); residual=live[:j]+live[j+1:]
        lo,hi=(rec(cofactor(t,len(live),j,v),residual,order[1:]) for v in (0,1))
        if lo==hi: return lo
        return nodes.setdefault((k,lo,hi),2+len(nodes))
    rec(t,tuple(range(n)),order)
    return len(nodes)

functions=0
for n in range(1,4):
    par=sum((i.bit_count()%2)<<i for i in range(1<<n)); full=(1<<(1<<n))-1
    scores=[]
    for t in range(1,full):
        b=min(obdd(t,n,o) for o in permutations(range(n)))
        scores.append((Fraction(dt(t,n),b),t))
    r=Fraction((1<<n)-1,2*n-1)
    assert max(v for v,_ in scores)==r
    winners={t for v,t in scores if v==r}
    assert winners==({par,par^full} if n!=2 else set(range(1,full)))
    functions+=full+1
checks=0
for n in range(4,201):
    for d in range(1,n):
        assert 3 * 5**(d-1) * (2*n-1) < 4 * 6**(d-1) * (2*n-1-d)
        checks+=1
print(f"PASS: {functions} truth tables over n=1..3 (constants handled separately); {checks} exact budget inequalities")
