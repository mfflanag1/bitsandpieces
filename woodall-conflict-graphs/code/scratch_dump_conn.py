"""Dump all weakly-connected configs with min_dicut(H) and a witness down-set."""
import itertools, sys, json
def win(s): return ((1<<(s%7))|(1<<((s+1)%7))|(1<<((s+2)%7)))
WIN=[win(s) for s in range(7)]
FREE=[[j for j in range(7) if not (WIN[s]>>j)&1] for s in range(7)]
POPT=[];QOPT=[]
for s in range(7):
    po=[];qo=[]
    for r in range(5):
        for extra in itertools.combinations(FREE[s], r):
            m=WIN[s]
            for j in extra: m|=(1<<j)
            po.append(m);qo.append(m&~WIN[s]&0x7f)
    POPT.append(po);QOPT.append(qo)

def sset(m): return sorted(j for j in range(7) if (m>>j)&1)

def process(combo):
    Ps=tuple(POPT[s][combo[s]] for s in range(7));Qs=tuple(QOPT[s][combo[s]] for s in range(7))
    nodes=set()
    for s in range(7): nodes.add(Ps[s]);nodes.add(Qs[s])
    nl=list(nodes);idx={x:i for i,x in enumerate(nl)};n=len(nl);par=list(range(n))
    def f(x):
        while par[x]!=x:par[x]=par[par[x]];x=par[x]
        return x
    for s in range(7):
        a=f(idx[Ps[s]]);b=f(idx[Qs[s]])
        if a!=b:par[a]=b
    if len(set(f(k) for k in range(n)))>1: return None
    ap=[(idx[Ps[s]],idx[Qs[s]]) for s in range(7)]
    best=None;bw=None
    for mask in range(1,(1<<n)-1):
        ok=True
        for (pi,qi) in ap:
            if (mask>>qi)&1 and not((mask>>pi)&1): ok=False;break
        if not ok: continue
        cut=sum(1 for (pi,qi) in ap if ((mask>>pi)&1) and not((mask>>qi)&1))
        if best is None or cut<best: best=cut;bw=mask
    B=[nl[i] for i in range(n) if (bw>>i)&1]
    return best,[sset(m) for m in B],[sset(p) for p in Ps]

if __name__=="__main__":
    out=open(sys.argv[1] if len(sys.argv)>1 else "results/c7_connected_dump.txt","w")
    total=0;maxb=-1
    from collections import Counter
    dist=Counter()
    for combo in itertools.product(range(16),repeat=7):
        r=process(combo)
        if r is None: continue
        total+=1
        best,B,Ps=r
        dist[best]+=1
        maxb=max(maxb,best)
        out.write(json.dumps({"min":best,"Ps":Ps,"witness":B})+"\n")
    out.write(f"# TOTAL connected={total} MAX={maxb} dist={dict(dist)}\n")
    out.close()
    print("connected",total,"MAX",maxb,"dist",dict(dist))
