#!/usr/bin/env python3
"""Exact verifier. No SciPy, no floating point, no optimizer."""
from collections import Counter
from fractions import Fraction as F
import json
from pathlib import Path

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization (-O, -OO or PYTHONOPTIMIZE).")

def generate(n):
    options = [(k,c) for k in range(1,n+1) for c in (0,1) if not c or k>=3]
    def walk(sizes, i, prefix):
        if sizes == 0:
            yield tuple(prefix)
        elif i < len(options):
            size,cycle=options[i]
            for copies in range(sizes//size+1):
                yield from walk(sizes-copies*size,i+1,prefix+[(size,cycle)]*copies)
    yield from walk(n,0,[])

def connected_cuts(n, spec):
    missing=set()
    k=0
    for size,cycle in spec:
        for i in range(k,k+size-1): missing.add((i,i+1))
        if cycle: missing.add((k,k+size-1))
        k+=size
    allmask=(1<<n)-1
    neighbors=[sum(1<<j for j in range(n) if j!=i and tuple(sorted((i,j))) not in missing)
               for i in range(n)]
    def connected(mask):
        seen=mask&-mask
        while True:
            more=seen
            for i,b in enumerate(neighbors):
                if (seen>>i)&1: more|=b&mask
            if more==seen: return seen==mask
            seen=more
    if not connected(allmask): return None
    C={mask for mask in range(1,allmask+1) if connected(mask)}
    return {mask for mask in C if allmask^mask in C}

src=json.loads(Path(__file__).with_name('boundary-certificates.json').read_text())
D={(r['n'],tuple(map(tuple,r['spec']))):r for r in src}
assert len(src)==len(D)
count=Counter()
tables={}
c4={}
tested=set()
for n in range(3,10):
    allmask=(1<<n)-1
    tables[n]=Counter()
    for spec in generate(n):
        valid=connected_cuts(n,spec)
        if valid is None:
            count['disconnected_types']+=1
            continue
        assert valid
        rec=D[n,spec]
        tested.add((n,spec))
        assert rec['name']=='+'.join(('C' if c else 'P')+str(s) for s,c in spec)
        data={r['root']:r for r in rec['roots']}
        want={mask for mask in range(1,allmask) if mask not in valid and mask < (allmask^mask)}
        assert set(data)==want and len(data)==len(rec['roots'])
        best=F(0)
        for mask,r in data.items():
            count['roots']+=1
            val=F(r['value'])
            assert 0<=val<=1
            w=list(map(F,r['weights']))
            assert len(w)==n and min(w)>=0
            assert sum(w[i] for i in range(n) if (mask>>i)&1)==1
            assert sum(w[i] for i in range(n) if not (mask>>i)&1)==1
            def loss(a): return sum(w[i] for i in range(n) if ((a^mask)>>i)&1)
            assert min(map(loss,valid))==val
            count['witness_connected_cuts']+=len(valid)
            d=[(a,F(z)) for a,z in r['dual']]
            assert all(a in valid and z>=0 for a,z in d) and sum(z for _,z in d)==1
            assert len({a for a,_ in d})==len(d)
            caps=list(map(F,r['caps']))
            assert len(caps)==2 and sum(caps)==val
            for i in range(n):
                cap=caps[0 if (mask>>i)&1 else 1]
                assert sum(z for a,z in d if ((a^mask)>>i)&1)<=cap
            count['dual_terms']+=len(d)
            best=max(best,val)
        price=F(2)/(2-best)
        assert price==F(rec['price'])
        tables[n][price]+=1
        count['connected_types']+=1
        if n>=8 and (4,1) in spec: c4[rec['name']]=price
assert set(D)==tested
for n,t in tables.items():
    print(f"n={n}:",", ".join(f"{p} × {t[p]}" for p in sorted(t)))
for name in sorted(c4):
    print(name,c4[name])
print(dict(sorted(count.items())))
