from fractions import Fraction as F
from itertools import product, permutations
from random import Random

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization (-O, -OO or PYTHONOPTIMIZE).")

def score(B,v,l): return v/F(B.bit_count()**l)
def prune(bs):
    out=[]
    for j,(i,B,v) in enumerate(bs):
        if any(i==i2 and S&B==S and w>=v and (S!=B or w>v or h<j) for h,(i2,S,w) in enumerate(bs) if h!=j):continue
        out.append((i,B,v))
    return out
def active(bs,l,eps):
    bs=prune(bs)
    # bs = (owner, mask, listed value)
    bs=sorted(bs,key=lambda x:score(x[1],x[2],l),reverse=True)
    used=0; grants={}; phantoms=set(); out=[]
    for i,B,v in bs:
        if i not in grants:
            if not B&used:
                grants[i]=v;used|=B;out.append((i,B,v))
        elif eps and i not in phantoms and not B&used and v<=eps*grants[i]:
            phantoms.add(i);used|=B;out.append((i,B,v))
    return out
def generic(bs,l):
    z=[score(B,v,l) for i,B,v in bs]
    return len(z)==len(set(z))
def price_score(B,G,l): return max([F(0)]+[score(S,v,l) for _,S,v in G if B&S])
def winner(report,G,l):
    z=[(score(B,v,l), B, price_score(B,G,l)*B.bit_count()**l) for B,v in report if score(B,v,l)>price_score(B,G,l)]
    if not z: return 0,F(0)
    _,B,p=max(z);return B,p
def check(truth,dev,others,l,eps):
    T=prune([(0,B,v) for B,v in truth]);D=prune([(0,B,v) for B,v in dev]);others=prune(others)
    truth=[(B,v) for _,B,v in T];dev=[(B,v) for _,B,v in D]
    if not generic(T+others,l) or not generic(D+others,l):return None
    G=active(others,l,eps)
    assert len(G)<=len(set(i for i,_,_ in others))*(2 if eps else 1)
    wT,pT=winner(truth,G,l);wD,pD=winner(dev,G,l)
    for w,R in [(wT,T),(wD,D)]:
        got=[B for i,B,v in active(R+others,l,eps) if i==0]
        assert (got[0] if got else 0)==w
    value=lambda X:max([F(0)]+[v for B,v in truth if B&X==B])
    uT=value(wT)-pT;uD=value(wD)-pD
    assert uD>=uT,(truth,dev,others,l,eps,uT,uD)
    return uD-uT
# Positive exponent abstract prices (not necessarily realizable), independent comparison logic.
truth=[F(1,2),F(4,5),F(33,40),F(17,20)]
dev=[F(0)]+[x-F(1,2) for x in truth[1:]]
scale=[1,2,2,2]
def choice(vals,prices):
    s=[(v/F(scale[i]),i) for i,v in enumerate(vals) if v>prices[i]]
    return max(s)[1] if s else None
grid=[F(0),F(1,10),F(1,4),F(3,10),F(8,25),F(2,5),F(1,2),F(4,5),F(9,10)]
abstract=0
for p in product(grid,repeat=4):
    if not any(dev[j]>p[j] for j in (1,2,3)):continue
    t=choice(truth,p);d=choice(dev,p)
    assert d is not None
    assert truth[d]-p[d]>F(1,2)
    assert truth[d]-p[d]>=(0 if t is None else truth[t]-p[t])
    abstract+=1
# Positive exponent actual profiles, full greedy runs checked.
rng=Random(17);positive=0;strict=0
for eps in (F(0),F(1,5),F(9,10),F(2)):
  for n in (2,3,5):
    d=2;q=(2 if eps else 1)*(n-1)*8+1;m=1+d*q
    Bs=[((1<<d)-1)<<(1+d*j) for j in range(q)]
    truth=[(1,F(1,2))]+[(B,F(3,4)+F(j+1,8*(q+1))) for j,B in enumerate(Bs)]
    dev=[(B,v-F(1,2)) for B,v in truth[1:]]
    assert check(truth,dev,[],1,eps)>0
    for _ in range(100):
      others=[]
      for i in range(1,n):
        for _ in range(rng.randrange(1,5)):
          z=0
          for x in rng.sample(range(m),rng.randrange(1,min(m,16)+1)):z|=1<<x
          others.append((i,z,F(rng.randrange(1,997),997)))
      u=check(truth,dev,others,1,eps)
      if u is not None: positive+=1;strict+=(u>0)
# Zero exponent small-phantom upper witness. Enumerate one unknown's zero, one or two listed bids.
zero=0;strict0=0
for eps in (F(0),F(1,4),F(3,4),F(19,20)):
    b,a,d,h=[eps+F(j,5)*(1-eps) for j in range(1,5)]
    k=(a-b+eps+a)/2
    truth=[(1,a),(2,b)];dev=[(1,a),(2,d)]
    known=[(1,6,h),(1,1,k)]
    assert check(truth,dev,known+[(2,4,(h+1)/2)],0,eps)>0
    possible=[(2,B,v) for B in range(1,8) for v in [F(j,12) for j in range(1,13)]]
    profiles=[[]]+[[x] for x in possible]
    profiles+=([p,q] for p,q in permutations(possible,2) if p[1]!=q[1])
    for bids in profiles:
        u=check(truth,dev,known+bids,0,eps)
        if u is not None:zero+=1;strict0+=(u>0)
# Merge equality variant and upper boundary: exact two active grants replaced by union at original max.
merges=0
for eps in (F(0),F(1,4),F(1),F(2)):
    others=[(1,1,F(1)),(2,2,F(4,5)),(3,4,F(9,10)),(3,2|8,F(3,10)),(4,8,F(1,2))]
    G=active(others,0,eps)
    H=active([(1,3,F(1))]+[x for x in others if x[0] not in (1,2)],0,eps)
    assert [x for x in G if x[0] not in (1,2)]==[x for x in H if x[0]!=1]
    for B in range(1,16): assert price_score(B,H,0)>=price_score(B,G,0);merges+=1
print('PASS',abstract,'abstract utility-price comparisons;',positive,'full positive-exponent profiles,',strict,'strict gains;',zero,'full zero-exponent profiles,',strict0,'strict gains;',merges,'merge-price tests')

# Two-bidder boundary: independent finite rational menu tests (integer units 1/16).
types=set()
for raw in product((0,4,8,12,16),repeat=3):
  L=prune([(0,B,v) for B,v in zip((1,2,3),raw) if v])
  if generic(L,0):types.add(tuple(sorted(((B,v) for _,B,v in L),key=lambda x:-x[1])))
types=sorted(types)
def menu_util(report,actual,prices):
  for B,v in report:
    if v>prices[B]:return actual[B]-prices[B]
  return 0
examined=safe=strict=unsafe=0
for en,ed in ((0,1),(1,4),(3,4),(1,1),(2,1)):
  for truth in types:
    actual=[max([0]+[v for S,v in truth if S&B==S]) for B in range(4)]
    for dev in types:
      if truth==dev:continue
      scores=set(v for _,v in truth+dev)
      prices=[p for p in range(1,17) if p not in scores]
      menus=[(0,0,0,0)]+[tuple(p if G&B else 0 for B in range(4)) for G in (1,2,3) for p in prices]
      if en:
        for G,H in ((1,2),(2,1)):
          for p in prices:
            for q in prices:
              if q<p and q*ed<=en*p:
                menus.append(tuple(p if G&B else q if H&B else 0 for B in range(4)))
      good=True;gain=False
      for P in menus:
        d=menu_util(dev,actual,P)-menu_util(truth,actual,P)
        examined+=1
        if d<0:good=False
        if d>0:gain=True
        if gain and not good:break
      if good:
        safe+=1
        assert not gain,(en,ed,truth,dev)
      elif gain:unsafe+=1
      strict+=gain
print('PASS two-bidder zero-exponent rational-menu tests',len(types),'irredundant types;',examined,'evaluations;',safe,'safe on grid (all zero gain),',unsafe,'both gain and loss')
