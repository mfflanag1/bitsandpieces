#!/usr/bin/env python3
from itertools import permutations
from functools import lru_cache
from math import ceil

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization (-O, -OO or PYTHONOPTIMIZE).")

def mat(n,arcs):return tuple(sum(1<<j for j in range(n) if i==j or (i,j) in arcs) for i in range(n))
def transpose(M):
    n=len(M);return tuple(sum(1<<i for i in range(n) if M[i]>>j&1) for j in range(n))
def sim(M,pi,sigma):
    used=0;result=[]
    for i in sigma:
        j=next((j for j in pi if M[i]>>j&1 and not used>>j&1),None)
        if j is not None:used|=1<<j;result.append((i,j))
    return frozenset(result)
def values(M,orders=None):
    n=len(M);T=transpose(M)
    @lru_cache(None)
    def rec(rest,used):
        if not rest:return used.bit_count()
        j=rest[0];avail=T[j]&~used
        if not avail:return rec(rest[1:],used)
        return min(rec(rest[1:],used|1<<i) for i in range(n) if avail>>i&1)
    p=permutations(range(n)) if orders is None else orders
    vals=[rec(pi,0) for pi in p]
    return max(vals),min(vals),len(vals)
def explicit_outcomes(M,pi):
    T=transpose(M);n=len(M)
    out=set()
    def go(k,used,edges):
        if k==n:out.add(frozenset(edges));return
        j=pi[k];avail=T[j]&~used
        if not avail:go(k+1,used,edges);return
        for i in range(n):
            if avail>>i&1:go(k+1,used|1<<i,edges+[(i,j)])
    go(0,0,[])
    return out
def verify_equivalence(M):
    n=len(M);P=list(permutations(range(n)))
    for pi in P:
        assert explicit_outcomes(M,pi)=={sim(M,pi,s) for s in P}
    return len(P)**2
def reciprocal(edges):return set(edges)|{(j,i) for i,j in edges}
def cyc(k):return {(i,(i+1)%k) for i in range(k)}
fixtures=[
    ("singleton",mat(1,set()),1),
    ("parallel2",mat(2,cyc(2)),2),
    ("directed3",mat(3,cyc(3)),2),
    ("directed4",mat(4,cyc(4)),3),
    ("directed5",mat(5,cyc(5)),4),
    ("reciprocalP4",mat(4,reciprocal({(0,1),(1,2),(2,3)})),3),
    ("reciprocalK23",mat(5,reciprocal({(i,j) for i in range(2) for j in range(2,5)})),None),
    ("tree",mat(5,{(1,0),(2,0),(3,2),(4,2)}),5),
    ("cycle3trees",mat(5,cyc(3)|{(3,1),(4,3)}),4),
    ("parallel2trees",mat(5,cyc(2)|{(2,0),(3,2),(4,2)}),5),
    ("cycle4trees",mat(6,cyc(4)|{(4,1),(5,4)}),5),
    ("alternating-high-both",mat(5,cyc(3)|{(3,0),(0,4)}),4),
    ("nonalternating",mat(3,{(0,1),(1,2),(0,2)}),3),
    ("mixedSCC",mat(7,cyc(3)|reciprocal({(3,4),(4,5),(5,6)})|{(i,j) for i in range(3) for j in range(3,7)}),None),
    ("two-cross-cycles",mat(6,cyc(3)|{(i+3,j+3) for i,j in cyc(3)}|{(i,j) for i in range(3) for j in range(3,6)}),None),
]
checks=0;eq=0
for label,M,exp in fixtures:
    b,w,c=values(M);checks+=c
    if exp is not None:assert b==exp,(label,b,exp)
    if label=="reciprocalK23":assert b>=ceil(3*len(M)/4)
    if label=="mixedSCC":assert b>=5
    if label=="two-cross-cycles":assert b>=4
    if label in ("tree","cycle3trees","parallel2trees","cycle4trees","alternating-high-both","nonalternating"):
        bt,wt,ct=values(transpose(M));checks+=ct;assert bt==b
    if len(M)<=4:eq+=verify_equivalence(M)
    print(label,len(M),b,w)
# feedback and acyclic/nonreciprocal explicit-order checks on targeted matrices.
P=mat(4,reciprocal({(0,1),(1,2),(2,3)})|{(0,3)})
assert values(P,[(0,2,1,3)])[0]>=3
Q=mat(6,cyc(3)|reciprocal({(2,3),(3,4),(4,5)}))
sigma=(0,1,3,4,5,2) # delete asymmetric vertex2; rest topological
assert values(Q,[sigma])[0]>=ceil((2*6-1)/3)
# Exhaustive fixed-order charge audit for all outcomes on these two fixtures.
for M,pi in [(P,(0,2,1,3)),(Q,sigma)]:
    n=len(M);rank={j:i for i,j in enumerate(pi)}
    for E in explicit_outcomes(M,pi):
        own={i:j for i,j in E};inv={j:i for i,j in E};J=set(range(n))-set(inv)
        F={own[j] for j in J}
        good=[j for j in J if M[own[j]]>>j&1]
        K={own[own[j]] for j in good}
        assert not F&K and len(F)==len(J) and len(K)==len(good)
        bad=[(j,own[j]) for j in J if j not in good]
        assert all(rank[i]<rank[j] for j,i in bad)
        assert len({v for z in bad for v in z})==2*len(bad)
        assert 3*len(E)>=2*n-len(bad)
print("PASS:",checks,"priority orders;",eq,"direct buyer/order vs item-scan comparisons; charge matching exact")
