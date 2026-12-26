from math import gcd,lcm
from collections import Counter

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization (-O, -OO or PYTHONOPTIMIZE).")

def exact_choice(n,A,B):
  E=2*((A-B)//2+1)
  D=None
  for s in range(1,B):
    g=gcd(n,s)
    for u in range(1,g):
      q=s*u//g; r=s-q; a=n*u//g
      if a-q<=A<=a+r:
        D=(s,q,a);break
    if D:break
  # Independently enumerate possible literal integer per-axis counts, no gcd parameterization.
  check=None
  for s in range(1,B):
    for q in range(1,s):
      if n*q%s:continue
      a=n*q//s
      if a-q<=A<=a+s-q:
        check=(s,q,a);break
    if check:break
  assert D==check
  d=D[0] if D else B+1
  if B<=min(E,d): return 'pool',B,None
  if d<=E: return 'disjoint',d,D
  assert A>B
  return 'overlap',E,None
def cyclic(residents,q,count,wrong=()):
  assert len(residents)>=q>0 and len(wrong)<=q and set(wrong)<=set(residents)
  order=list(wrong)+[i for i in residents if i not in wrong]
  return [set(order[(j*q+k)%len(order)] for k in range(q)) for j in range(count)]
def grid(n,B):
  D=lcm(*range(1,B)) if B>1 else 1
  Q=2*D+1;P=(n-1)**2;base=Q**P;L=D*n*n*(n-1)+1
  w=[[base]*n for _ in range(n)];z=1
  for r in range(1,n):
    for c in range(1,n):
      w[r][c]+=z;w[0][0]+=z;w[r][0]-=z;w[0][c]-=z;z*=Q
  h=[n-1]+[-1]*(n-1)
  R=[[L*w[r][c]+h[c] for c in range(n)] for r in range(n)]
  C=[[L*w[r][c]+h[r] for c in range(n)] for r in range(n)]
  mu=n*L*base
  assert all(z>0 for row in R+C for z in row)
  assert all(sum(row)==mu for row in R)
  assert all(sum(C[r][c] for r in range(n))==mu for c in range(n))
  return R,C,mu
def construct(n,A,B,kind,k,data):
  if kind=='pool':
    U=[set(range(A,n)) for _ in range(B)]+[{i} for i in range(A)]
    return U,[set() for _ in range(n)],None
  if kind=='disjoint':
    s,q,a=data
    # first a agent indices are always max-correct row residents
    R=list(range(a));C=list(range(a,n))
    U=cyclic(R,q,n,[i for i in R if i>=A])
    V=cyclic(C,s-q,n,[i for i in C if i<A])
    return U,V,s
  s=k//2;delta=A-B;r=k-delta
  assert r in (1,2) and delta>0
  S=set(range(s))
  U=[S]*r+cyclic(list(range(s,A)),s,n-r)
  V=[S]*delta+cyclic(list(range(A,n)),s,n-delta)
  assert len(U)==len(V)==n
  return U,V,k
def verify(n,A,B):
  kind,k,data=exact_choice(n,A,B)
  R,C,mu=grid(n,B)
  U,V,den=construct(n,A,B,kind,k,data)
  if den is not None:
    co=Counter(i for S in U+V for i in S)
    assert set(co)==set(range(n)) and all(x==den for x in co.values())
    assert not (set().union(*V)&set(range(A)))-V[0]
    assert not (set().union(*U)&set(range(A,n)))-U[0]
  # Full valuation replay using common scale without Fraction repeated reductions.
  D=lcm(*range(1,k+1))
  util=[0]*n;maxcap=0
  for r in range(n):
    for c in range(n):
      S=U[r]|V[c];sz=len(S)
      assert 1<=sz<=k
      if den:
        for i in S:
          assert (int(i in U[r])+int(i in V[c]))*sz==den
      maxcap=max(maxcap,sz)
      for i in S:util[i]+=(R if i<A else C)[r][c]*(D//sz)
  assert min(util)>=D*mu
  assert maxcap==k
  return kind,k,n*n
counts=Counter();cells=0
for n in range(2,22):
  for B in range(1,n//2+1):
    kind,k,c=verify(n,n-B,B);counts[kind]+=1;cells+=c
for n in (23,29,31,37):
  for B in (n//3,n//2):
    kind,k,c=verify(n,n-B,B);counts[kind]+=1;cells+=c
    assert k==min(B,n-2*B+1)
    print('prime',n,B,k,kind)
for p in (5,7,11,13):
  for g in (2,3,4):
    n=g*p;B=n//(g+1)
    kind,k,c=verify(n,n-B,B);counts[kind]+=1;cells+=c
    assert k==B
    print('composite',n,B,k)
print('PASS',sum(counts.values()),'explicit integral-grid allocations;',cells,'cells;',dict(sorted(counts.items())),'; independent arithmetic counts agree')
