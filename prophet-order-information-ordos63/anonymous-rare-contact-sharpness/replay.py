from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from random import Random

bin_cases=0
for n in range(2,8):
    for k in range(n):
        bins=Counter((p[0],tuple(sorted(p[1:]))) for p in permutations(range(n),k+1))
        assert len(bins)==n*comb(n-1,k)
        assert set(bins.values())=={factorial(k)}
        bin_cases+=1

# Independent enumerator of heterogeneous successes and finite hidden positions.
# Work in integer numerators with the common denominator for the Bernoulli laws.
stock_cases=0
rng=Random(21)
for n in range(2,8):
    for _ in range(8):
        probs=[rng.randrange(11) for _ in range(n-1)]
        positions=Counter()
        totals=Counter()
        order=list(permutations(range(n)))
        for hits in product((0,1), repeat=n-1):
            w=prod(p if hit else 10-p for p,hit in zip(probs,hits))
            if not w: continue
            k=sum(hits)
            totals[k]+=w
            for p in order:
                positions[(k,p[0],tuple(sorted(s for s,h in zip(p[1:],hits) if h)))]+=w
        for k,w in totals.items():
            expected=w*factorial(k)*factorial(n-1-k)
            assert sum(row[0]==k for row in positions)==n*comb(n-1,k)
            assert all(weight==expected for row,weight in positions.items() if row[0]==k)
        stock_cases+=1

product_cases=0
for m in range(1,10):
    for _ in range(120):
        q=[rng.randrange(21) for _ in range(m)]
        S=sum(q)
        for k in range(1,m+1):
            e=sum(prod(a) for a in combinations(q,k))
            assert e*m**k<=comb(m,k)*S**k
            product_cases+=1

assert sum(Q(33,20)**i/factorial(i) for i in range(5))>5
assert Q(1)-Q(17,20)/5==Q(83,100)
assert Q(17,20)-Q(1,40)==Q(33,40)
assert Q("0.8246331175138078072310110")<Q(33,40)
print(f"PASS: {bin_cases} bin cases, {stock_cases} heterogeneous position fixtures, {product_cases} product-sum comparisons, four exact tail constants.")
