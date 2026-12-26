"""Independent exact checks for the normalized one-missing-edge theorem."""
from itertools import product
from math import lcm
from fractions import Fraction

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization (-O, -OO or PYTHONOPTIMIZE).")

def compositions(total, m):
    if m == 1:
        yield (total,)
        return
    for x in range(total + 1):
        yield from ((x,) + xs for xs in compositions(total-x, m-1))

def formula(m, n):
    M = m-2
    L = max(2, (M+n-2)//(n-1))
    return Fraction(max(2,M)+L, max(2,M)+L-1)

def repair(V):
    """Compute best local repair, using items 0 and 1 as non-neighbors."""
    n,m=len(V),len(V[0])
    owners=[max(range(n),key=lambda i: V[i][g]) for g in range(m)]
    W=sum(V[owners[g]][g] for g in range(m))
    a=owners[0]
    if owners[1]!=a or a in owners[2:]:
        return W,W
    drop=min(V[a][g]-V[i][g] for g in (0,1) for i in range(n) if i!=a)
    add=min(V[owners[g]][g]-V[a][g] for g in range(2,m))
    return W,W-min(add,drop)

def connected(S):
    if not S:
        return True
    seen={next(iter(S))}
    while True:
        next_seen=seen|{u for u in S for v in seen if u!=v and {u,v}!={0,1}}
        if next_seen==seen:
            return seen==S
        seen=next_seen

def assignments(m,n):
    all_alloc=list(product(range(n),repeat=m))
    masks={tuple(g for g in range(m) if mask>>g&1):
           connected({g for g in range(m) if mask>>g&1}) for mask in range(1<<m)}
    ok=[A for A in all_alloc if all(masks[tuple(g for g,i in enumerate(A) if i==a)]
                                    for a in range(n))]
    return all_alloc,ok

def exhaustive(V, all_alloc, ok):
    def W(A):
        return sum(V[i][g] for g,i in enumerate(A))
    return max(map(W,all_alloc)),max(map(W,ok))

def witness(m,n):
    M=m-2
    if M==1:
        return [(1,1,0)]+[(0,0,2)]*(n-1)
    L=max(2,(M+n-2)//(n-1))
    K=lcm(2,L)
    out=[(K//2,K//2)+(0,)*M]
    for i in range(n-1):
        S={(i*L+j)%M for j in range(L)}
        out.append((0,0)+tuple(K//L if j in S else 0 for j in range(M)))
    return out

def structural_opt(V):
    """For the sharpness profiles, test the best source-agent pile directly."""
    # The opponents all value both first goods at zero. If the first owner
    # takes zero or one missing-edge endpoint, submit every other good to its
    # best other owner. If it takes both, it needs exactly one extra good.
    W=sum(max(row[g] for row in V[1:]) for g in range(2,len(V[0])))
    a,b=V[0][:2]
    d=min(max(row[g] for row in V[1:]) for g in range(2,len(V[0])))
    return W+a+b,max(W+a,W+b,W+a+b-d)

def main():
    checked=0
    for m,n,D in [(3,4,4),(4,3,3),(4,4,2),(5,3,2),(6,2,2)]:
        A,B=assignments(m,n)
        local=0
        for V in product(list(compositions(D,m)),repeat=n):
            U,C=exhaustive(V,A,B)
            assert repair(V)==(U,C),(m,n,D,V,U,C,repair(V))
            assert Fraction(U,C)<=formula(m,n)
            local+=1
        checked+=local
        print(f"grid m={m} n={n} denominator={D}: {local} profiles")
    sharp=0
    for m in range(3,41):
        for n in range(2,41):
            V=witness(m,n)
            assert len(set(map(sum,V)))==1
            U,C=structural_opt(V)
            assert repair(V)==(U,C)
            assert Fraction(U,C)==formula(m,n)
            sharp+=1
    independent_sharp=0
    for m in range(3,8):
        for n in range(2,5):
            V=witness(m,n)
            U,C=exhaustive(V,*assignments(m,n))
            assert Fraction(U,C)==formula(m,n)
            independent_sharp+=1
    print(f"{checked} profiles checked by exhaustive allocations; {sharp} sharpness pairs; "
          f"{independent_sharp} sharpness pairs also brute-forced.")

if __name__=="__main__":
    main()
