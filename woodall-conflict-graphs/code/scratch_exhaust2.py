"""Lean exhaustive: connectivity prefilter, full min_dicut only on connected configs.
No symmetry filtering (cheap inner makes full 16^7 feasible in batches)."""
import itertools, sys, time

def win(s): return ((1<<(s%7))|(1<<((s+1)%7))|(1<<((s+2)%7)))
WIN=[win(s) for s in range(7)]
FREE=[[j for j in range(7) if not (WIN[s]>>j)&1] for s in range(7)]
POPT=[]
QOPT=[]
for s in range(7):
    po=[];qo=[]
    for r in range(5):
        for extra in itertools.combinations(FREE[s], r):
            m=WIN[s]
            for j in extra: m|=(1<<j)
            po.append(m); qo.append(m & ~WIN[s] & 0x7f)
    POPT.append(po); QOPT.append(qo)

def min_dicut_connected(Ps, Qs):
    nodes=set()
    for s in range(7):
        nodes.add(Ps[s]); nodes.add(Qs[s])
    nl=list(nodes); idx={x:i for i,x in enumerate(nl)}; n=len(nl)
    ap=[(idx[Ps[s]], idx[Qs[s]]) for s in range(7)]
    best=3
    for mask in range(1,(1<<n)-1):
        ok=True
        for (pi,qi) in ap:
            if (mask>>qi)&1 and not((mask>>pi)&1): ok=False;break
        if not ok: continue
        cut=0
        for (pi,qi) in ap:
            if ((mask>>pi)&1) and not((mask>>qi)&1): cut+=1
        if cut<best:
            best=cut
            if best<=1: break   # early exit: we only need to know if <=1 (max claim)
    return best

def run(fix0=None):
    t0=time.time()
    worst=-1; wex=None; nconn=0; count=0
    rng0 = [fix0] if fix0 is not None else range(16)
    P0=POPT[0];Q0=QOPT[0]
    P1,P2,P3,P4,P5,P6=(POPT[s] for s in range(1,7))
    Q1,Q2,Q3,Q4,Q5,Q6=(QOPT[s] for s in range(1,7))
    for i0 in rng0:
      p0=P0[i0]
      for i1 in range(16):
       for i2 in range(16):
        for i3 in range(16):
         for i4 in range(16):
          for i5 in range(16):
           for i6 in range(16):
            count+=1
            Ps=(p0,P1[i1],P2[i2],P3[i3],P4[i4],P5[i5],P6[i6])
            Qs=(Q0[i0],Q1[i1],Q2[i2],Q3[i3],Q4[i4],Q5[i5],Q6[i6])
            # union-find connectivity over the 14 (with dedup) endpoints
            nodes=set()
            for s in range(7): nodes.add(Ps[s]); nodes.add(Qs[s])
            idx={x:k for k,x in enumerate(nodes)}; n=len(nodes)
            par=list(range(n))
            def find(x):
                while par[x]!=x: par[x]=par[par[x]]; x=par[x]
                return x
            for s in range(7):
                a=find(idx[Ps[s]]); b=find(idx[Qs[s]])
                if a!=b: par[a]=b
            roots=set(find(k) for k in range(n))
            if len(roots)>1: continue
            nconn+=1
            mc=min_dicut_connected(Ps,Qs)
            if mc>worst:
                worst=mc; wex=(Ps,Qs)
                print(f"[max={mc}] Ps={[sorted(j for j in range(7) if (p>>j)&1) for p in Ps]}",flush=True)
    print(f"slice fix0={fix0}: scanned={count} connected={nconn} MAXmin_dicut={worst} time={time.time()-t0:.0f}s",flush=True)
    return worst

if __name__=="__main__":
    if len(sys.argv)>1 and sys.argv[1]=="slice":
        run(fix0=int(sys.argv[2]))
    else:
        overall=-1
        for i0 in range(16):
            w=run(fix0=i0)
            overall=max(overall,w)
        print("OVERALL MAX min_dicut(H) =", overall)
