#!/usr/bin/env python3
from math import isqrt, prod

def prime(p):
    return p >= 3 and p % 2 and all(p%d for d in range(3,isqrt(p)+1,2))

def walk(k):
    prefixes = tested = 0
    solutions=[]
    def dfs(P,r,f):
        nonlocal prefixes,tested
        prefixes += 1
        left=k-len(P)
        if left==1:
            for x in range(1,(k+P[0]-2)//2+1,2):
                p,t=divmod(2*f-x,2*f-r)
                if not t and p>P[-1] and prime(p):
                    solutions.append((P+(p,),x))
            return
        q=P[-1]+2 if P else 3
        # Walk until the exact decreasing Euler upper bound fails.
        while (r*q**left>2*f*(q-1)**left) if P else (q<2*k):
            tested += 1
            if prime(q) and r*q < 2*f*(q-1):
                dfs(P+(q,),r*q,f*(q-1))
            q+=2
    dfs((),1,1)
    return prefixes,tested,solutions

a,b=walk(5),walk(6)
assert a==(130,504,[])
P=(3,5,17,257,117163,148727)
assert b==(18346,143959,[(P,3)])
R=prod(P)
assert R==1141967133868035 and R-2*prod(p-1 for p in P)==3
assert 3**32 < 2*R < 4*R < 3**33
assert 17**12 < 2*R < 4*R < 17**13
print('k=5: 130 prefixes, 504 odd candidates, no surviving support')
print('k=6: 18346 prefixes, 143959 odd candidates; sole support fails exponent bound')
