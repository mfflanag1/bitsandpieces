from fractions import Fraction as F
from itertools import combinations
def Ico(a,b): return set(range(a,b))
# ---------- F1 ----------
def F1(m):
    n=m+1
    def g1(k): return m-1 if (k==3 or k==m) else 0
    def g2(k): return m-1 if (k==2 or k==3) else 0
    def g3(k):
        if k<3: return 1
        if k==m: return m-1
        if k==4: return m-4
        return 0
    def phi(k): return 1 if k<m else m-2
    return n,[g1,g2,g3,phi],phi
def F2(m,h):
    n=m+h; rho=h-2; D=rho*(rho-1)
    Q=Ico(2,m); K=Ico(m+2,m+h)
    def u(k):
        if k==1: return D
        if k in Q: return D
        if k in (m,m+1): return 3*D
        if k in K: return (2*rho-1)*(rho-1)
        return 0
    def z(k):
        if k==0: return 4*D
        if k in Q: return D
        if k in K: return 2*(rho*rho-1)
        return 0
    def w(kap):
        def f(k):
            if k==0: return D
            if k in Q: return D
            if k in (m,m+1): return 3*D
            if k in K and k!=kap: return rho*(2*rho-1)
            return 0
        return f
    def phi(k): return D if k<m else 2*D
    def q(j):
        return lambda k: phi(k)+(D if k==0 else 0)-(D if k==j else 0)
    gens=[u,z,phi]+[ (w(j) if j in K else (q(j) if j in Q else phi)) for j in range(n)]
    return n,gens,phi,D
def F3(m,h):
    n=m+h; Q=Ico(3,m)
    def a(k):
        return (2 if k==0 else 0)+(3 if k==2 else 0)+(1 if k in Q else 0)+(5 if k==m else 0)+(3 if m<k<m+h-1 else 0)
    def b(k):
        return (2 if k==1 else 0)+(1 if k==2 else 0)+(1 if k in Q else 0)+(4 if k==m else 0)+(3 if m<k<m+h else 0)
    def c(k):
        return (1 if k in Q else 0)+((3*h+4) if k==m+h-1 else 0)
    def phi(k):
        if k<2: return 1
        if k==2: return 2
        if k<m: return 1
        return 3
    def q(j): return lambda k: phi(k)+(1 if k==0 else 0)-(1 if k==j else 0)
    gens=[a,b,c,phi]+[(q(j) if j in Q else phi) for j in range(n)]
    return n,gens,phi
def FA(p,q):
    n=p+q+2; f=p+q; g=p+q+1
    def Pi(k): return 2 if k<2 else 1
    def Sig(k): return 0 if k==p else (2 if k==p+1 else 1)
    def Sig2(k): return 0 if k==p else (4 if k==p+1 else 1)
    def A0(k): return 1 if k<p+q else 2
    def A1(k):
        if k<p: return Pi(k)
        if k<p+q: return Sig(k)
        return 0 if k==f else 2
    def A2(k):
        if k<p: return Pi(k)
        if k<p+q: return Sig2(k)
        return 0
    def A3(i):
        oth = 1 if i==0 else 0
        def fn(k):
            if k<p: return 0 if k==i else (2 if k==oth else 1)
            if k<p+q: return Sig(k)
            return 2
        return fn
    def A4(j):
        def fn(k):
            if k<p: return Pi(k)
            if k<p+q: return 0 if (k==p or k==j) else 1
            return 0 if k==f else 4
        return fn
    gens=[A0,A1,A2]+[(A3(j) if j<p else (A4(j) if p+1<=j<p+q else A0)) for j in range(n)]
    return n,gens,A0
def FB(q):
    n=q+3; f=q+1; g=q+2
    def B0(k): return 1 if k<=q else q-1
    def B1(k): return [0,q,q-1][k] if k<3 else (0 if k<=q else (q if k==f else 0))
    def B2(k): return [q,0,q-1][k] if k<3 else (0 if k<=q else (0 if k==f else q))
    def B3(k):
        if k==0: return 1
        if k==1: return 1
        if k==2: return 0
        if k<=q: return 1
        return q-1 if k==f else q
    return n,[B0,B1,B2,B3],B0
def S(gens,K): return [sum(g(k) for k in K) for g in gens]
ok=True
def chk(c,msg):
    global ok
    if not c: ok=False; print("FAIL",msg)
for m in range(4,12):
    n,G,phi=F1(m)
    chk(all(sum(g(k) for k in range(n))==2*m-2 for g in G),('F1tot',m))
    chk(all(g(k)>=0 for g in G for k in range(n)),('F1nn',m))
    chk(all(any(g(k)==0 for g in G) for k in range(n)),('F1cov',m))
    chk(min(S(G,{2,m}))>=m-1 and min(S(G,{3,m}))>=m-1,('F1pair',m))
    for i in range(3): chk(min(S(G,{i,3}))>0,('F1p3',m,i))
    chk(min(S(G,{3,m}))>0,'')
    if m>=5: chk(min(S(G,{3,4}))>0,('F134',m))
    if m==6: chk(min(S(G,{2,3,4,6}))<min(S(G,{2,3,4,5,6})),('F1ext6',))
    if m>=7:
        for k in range(5,m): chk(min(S(G,{3,4}))<min(S(G,{3,4,k})),('F1ext7',m,k))
    chk(min(S(G,{m}))==0,'F1slack')
for m in range(2,8):
  for h in range(4,9):
    n,G,phi,D=F2(m,h); rho=h-2; K=Ico(m+2,m+h); Q=Ico(2,m); H=Ico(m,m+h)
    chk(all(sum(g(k) for k in range(n))==D*(m+2*h) for g in G),('F2tot',m,h))
    chk(all(g(k)>=0 for g in G for k in range(n)),'F2nn')
    chk(all(any(g(k)==0 for g in G) for k in range(n)),('F2cov',m,h))
    chk(max(g(1) for g in G)<=D,'F2p2')
    chk(min(S(G,H-{m}))>=2*D*(h-1) and min(S(G,H-{m+1}))>=2*D*(h-1),('F2Hm',m,h))
    for kap in K: chk(min(S(G,{0,m,m+1}|(K-{kap})))>=D*(2*h-1),('F2third',m,h,kap))
    chk(min(S(G,H))==2*D*(h-1) and S(G,H)[1]==2*D*(h-1),('F2H',m,h))
    for i in range(1,n): chk(min(S(G,{0,i}))>=D,('F2pair',m,h,i))
for m in range(3,9):
  for h in range(2,8):
    n,G,phi=F3(m,h); Q=Ico(3,m); H=Ico(m,m+h)
    chk(all(sum(g(k) for k in range(n))==m+3*h+1 for g in G),('F3tot',m,h))
    chk(all(g(k)>=0 for g in G for k in range(n)),'F3nn')
    chk(all(any(g(k)==0 for g in G) for k in range(n)),('F3cov',m,h))
    for j in Q: chk(max(g(j) for g in G)<=1,'F3Q')
    chk(min(S(G,H|{2}))>=3*h+2,('F3Hp3',m,h)); chk(min(S(G,H|{0}))>=3*h+1,('F3Hp1',m,h))
    chk(min(S(G,H))==3*h-1 and S(G,H)[0]==3*h-1,('F3H',m,h))
    for j in Q:
        for i in range(n):
            if i!=j: chk(min(S(G,{i,j}))>=1,('F3pairQ',m,h,i,j))
    if m==3:
        chk(min(S(G,{0,m+h-1}))>0 and min(S(G,{2,m+h-1}))>0,'F3m3a')
        for i in range(m,m+h-1): chk(min(S(G,{i,m+h-1}))>0,'F3m3b')
        chk(min(S(G,{0,2,m+h-1}))<min(S(G,{0,1,2,m+h-1})),'F3m3c')
for p in range(2,7):
  for q in range(2,7):
    n,G,phi=FA(p,q); f=p+q; g=p+q+1; P=Ico(0,p); Qs=Ico(p,p+q)
    chk(all(sum(x(k) for k in range(n))==p+q+4 for x in G),('FAtot',p,q))
    chk(all(x(k)>=0 for x in G for k in range(n)),'FAnn')
    chk(all(any(x(k)==0 for x in G) for k in range(n)),('FAcov',p,q))
    chk(all(sum(x(k) for k in P)+x(f)==p+2 and sum(x(k) for k in Qs)+x(g)==q+2 for x in G),('FAblk',p,q))
    chk(all(x(p)+x(i)<=2 for x in G for i in P),'FAy1')
    chk(all(x(g)>=x(f) for x in G),'FAgf')
    chk(min(S(G,{f,g}))==0,'FAfg')
for q in range(3,10):
    n,G,phi=FB(q); f=q+1; g=q+2; Qs=Ico(1,q+1)
    chk(all(sum(x(k) for k in range(n))==3*q-1 for x in G),('FBtot',q))
    chk(all(x(k)>=0 for x in G for k in range(n)),'FBnn')
    chk(all(any(x(k)==0 for x in G) for k in range(n)),('FBcov',q))
    chk(all(x(0)+x(f)==q and sum(x(k) for k in Qs)+x(g)==2*q-1 for x in G),'FBblk')
    chk(max(S(G,Qs-{1}))<=q-1 and max(S(G,{0}|(Qs-{2})))<=q,'FBub')
    chk(min(S(G,{f,g}))==q,'FBfg')
print("ALL OK" if ok else "FAILURES")
