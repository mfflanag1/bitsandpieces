#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product
from math import lcm

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization (-O, -OO or PYTHONOPTIMIZE).")

def build(n,clauses,target=False):
    H=3*len(clauses)+1;eta=F(1,4**(n-1)*2*H*2**(n+1))
    G={};end={}
    def bank(name,groups=(),e=0):
        assert name not in G
        G[name]=[[(j,F(d)) for j,d in group] for group in groups]
        end[name]=F(e)
        assert all(d>0 for group in G[name] for _,d in group)
        dest=[j for group in G[name] for j,_ in group]
        assert name not in dest and len(dest)==len(set(dest))
        assert len(groups)<=2
    bank("D")
    bank("A",[[("B",1)],[("X1",1)]],1)
    bank("B",[[("Y1",1)],[("A",1)]])
    bank("X"+str(n+1));bank("Y"+str(n+1))
    for i in range(1,n+1):
        L=F(1,4**(i-1))
        for sign,xy,fg in [(1,"X","F"),(-1,"Y","G")]:
            occ=[(j,p) for j,cl in enumerate(clauses) for p,l in enumerate(cl) if l==sign*i]
            group=[(fg+str(i),L/2)]
            group += [(f"O{j}_{p}",L/(2*H)) for j,p in occ]
            group += [("D",L/2-len(occ)*L/(2*H))]
            bank(xy+str(i),[group])
            bank(fg+str(i),[[(f"P{i}",L/4)],[(f"Q{i}",L/4)]])
            for j,p in occ:
                bank(f"O{j}_{p}",[[("D",L/(4*H))],[(f"C{j}",L/(4*H))]])
        bank(f"P{i}",[[("D",L/4)],[(f"X{i+1}",L/4)]])
        bank(f"Q{i}",[[(f"Y{i+1}",L/4)]])
    aux=len(G)+len(clauses);R=aux+1
    for j in range(len(clauses)):
        if target:bank(f"C{j}",[[("T",eta)]])
        else:
            bank(f"C{j}",[[(f"R{j}_{l}",eta/R) for l in range(R)]])
            for l in range(R):bank(f"R{j}_{l}",[[("D",eta/R)]])
    if target:bank("T",[[("D",len(clauses)*eta)]])
    assert all(j in G for groups in G.values() for group in groups for j,_ in group)
    assert {(i,j) for i,groups in G.items() for group in groups for j,_ in group if j in {"A","B"}}=={("A","B"),("B","A")}
    # Topological order for the downstream graph. This also certifies no other cycle.
    todo=set(G)-{"A","B"};order=[]
    parents={j:{i for i,gg in G.items() for gr in gg if any(k==j for k,d in gr)} for j in todo}
    while todo:
        layer=sorted(j for j in todo if not parents[j]&todo)
        assert layer
        order+=layer;todo-=set(layer)
    return G,end,order,eta,aux,R

def clear(data,x):
    G,end,order,eta,aux,R=data
    p={};asset={};default={}
    def settle(i,a):
        groups=[[(j,d-x if {i,j}=={"A","B"} else d) for j,d in gr] for gr in G[i]]
        owed=sum(d for gr in groups for j,d in gr)
        assert a>=0
        out={};remaining=a
        for gr in groups:
            d=sum(v for j,v in gr)
            pay=min(d,remaining)
            if d:
                out.update({j:pay*v/d for j,v in gr})
            else:out.update({j:F(0) for j,v in gr})
            remaining-=pay
        return out,a<owed
    def receive(i):return end[i]+sum(v for (a,b),v in p.items() if b==i)
    for i in ["A","B"]+order:
        asset[i]=receive(i);o,default[i]=settle(i,asset[i])
        p.update({(i,j):v for j,v in o.items()})
    assert p["B","A"]==0
    for i in G:
        a=receive(i);o,d=settle(i,a)
        assert a==asset[i] and d==default[i]
        assert all(p[i,j]==v for j,v in o.items())
    assert p["A","X1"]==x and p["B","Y1"]==1-x and default["B"]
    return p,asset,default

def itinerary(bits):
    r=F(1,2)
    for t in reversed(bits):r=1-r/2 if t else r/2
    return r
def sat(bits,clauses):return all(any(bool(bits[abs(l)-1])==(l>0) for l in cl) for cl in clauses)

def run(n,clauses):
    data=build(n,clauses);target=build(n,clauses,True)
    eta=data[3];N=data[4];R=data[5]
    centers={itinerary(bits):bits for bits in product([0,1],repeat=n)}
    tests=set(centers)|{F(j,2**(n+2)) for j in range(2**(n+2)+1)}
    ok_count=0;ok_target=0;maxmargin=0
    for x in sorted(tests):
        p,a,d=clear(data,x);pt,at,dt=clear(target,x)
        r=x;bit=[]
        for i in range(1,n+1):
            L=F(1,4**(i-1));assert a[f"X{i}"]==r*L and a[f"Y{i}"]==(1-r)*L
            bit.append(int(r>F(1,2)))
            if x in centers:
                assert r!=F(1,2) and bit[-1]==centers[x][i-1]
                assert abs(r-F(1,2))>=F(1,2**(n+1))
            for j,cl in enumerate(clauses):
                for pos,l in enumerate(cl):
                    if abs(l)!=i:continue
                    excess=max(F(0),(r if l>0 else 1-r)-F(1,2))
                    assert p[f"O{j}_{pos}",f"C{j}"]==L/(2*(3*len(clauses)+1))*excess
                    if x in centers and bool(centers[x][i-1])==(l>0):
                        assert p[f"O{j}_{pos}",f"C{j}"]>=eta
            r=2*min(r,1-r)
        assert a[f"X{n+1}"]==r*F(1,4**n)
        assert a[f"Y{n+1}"]==(1-r)*F(1,4**n)
        count=sum(d.values())
        for j in range(len(clauses)):
            assert a[f"C{j}"]==at[f"C{j}"]
            assert all(d[f"R{j}_{l}"]==(a[f"C{j}"]<eta) for l in range(R))
        assert (count<=N)==(not dt["T"])  # replicas all solvent iff target solvent
        if not sat(bit,clauses):assert count>=R and dt["T"]
        if x in centers and sat(centers[x],clauses):assert count<=N and not dt["T"]
        if count<=N:ok_count+=1
        if not dt["T"]:ok_target+=1
    exists=any(sat(bits,clauses) for bits in centers.values())
    assert (ok_count>0)==exists and (ok_target>0)==exists
    print(n,len(clauses),len(tests),len(data[0]),"SAT" if exists else "UNSAT",ok_count,ok_target)
    return len(tests)*2
fixtures=[
    (1,[[1],[-1]]),
    (1,[[1,1,1]]),
    (2,[[1,2],[-1,2],[1,-2]]),
    (2,[[a*1,b*2] for a,b in product([1,-1],repeat=2)]),
    (3,[[a*1,b*2,c*3] for a,b,c in product([1,-1],repeat=3)]),
    (3,[[1,-2,3],[-1,2],[2,2,-3],[-2,3]]),
    (4,[[1],[-2],[3],[-4],[1,2,3]]),
]
print("PASS:",sum(run(*a) for a in fixtures),"full exact Fraction clearing evaluations, source/itinerary/literal/default/target checks")
