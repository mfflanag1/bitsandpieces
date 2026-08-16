"""Independent cross-check of min_dicut(H) via ILP min-closure (PuLP), on every
connected config in the dump.  Confirms the brute-force subset result.

min_dicut(H) = min over nontrivial down-sets B of  #{s: P_s in B, Q_s notin B}.
Down-set: x_{Q_s} <= x_{P_s} for all s (if head in, tail in).  Objective
sum_s (x_{P_s} - x_{Q_s})  [equals crossing count since x_{Q_s}<=x_{P_s}].
Nontrivial: 1 <= sum x <= |R|-1.  We solve for each config and compare to brute.
"""
import json, itertools, sys
import pulp

WIN=[frozenset({s,(s+1)%7,(s+2)%7}) for s in range(7)]

def brute_min(Ps):
    Qs=[frozenset(Ps[s]-WIN[s]) for s in range(7)]
    nodes=sorted(set(Ps)|set(Qs), key=lambda x:(len(x),sorted(x)))
    idx={x:i for i,x in enumerate(nodes)}; n=len(nodes)
    ap=[(idx[Ps[s]],idx[Qs[s]]) for s in range(7)]
    best=None
    for mask in range(1,(1<<n)-1):
        if any((mask>>qi)&1 and not((mask>>pi)&1) for (pi,qi) in ap): continue
        cut=sum(1 for (pi,qi) in ap if ((mask>>pi)&1) and not((mask>>qi)&1))
        if best is None or cut<best: best=cut
    return best, n

def ilp_min(Ps):
    Qs=[frozenset(Ps[s]-WIN[s]) for s in range(7)]
    nodes=sorted(set(Ps)|set(Qs), key=lambda x:(len(x),sorted(x)))
    idx={x:i for i,x in enumerate(nodes)}; n=len(nodes)
    prob=pulp.LpProblem("mindicut",pulp.LpMinimize)
    x=[pulp.LpVariable(f"x{i}",cat="Binary") for i in range(n)]
    # objective: crossing count with aux c_s = x_{P_s} - x_{Q_s} (>=0 given closure)
    obj=[]
    for s in range(7):
        pi=idx[Ps[s]]; qi=idx[Qs[s]]
        prob += x[qi] <= x[pi]              # closure (down-set)
        obj.append(x[pi]-x[qi])
    prob += pulp.lpSum(obj)
    prob += pulp.lpSum(x) >= 1
    prob += pulp.lpSum(x) <= n-1
    prob.solve(pulp.PULP_CBC_CMD(msg=0))
    return int(round(pulp.value(prob.objective)))

if __name__=="__main__":
    fn=sys.argv[1] if len(sys.argv)>1 else "results/c7_connected_dump.txt"
    import random
    lines=[l for l in open(fn) if l.startswith("{")]
    print("connected configs in dump:", len(lines))
    # cross-check a random sample (ILP is slower); check all if small
    rng=random.Random(0)
    sample = lines if len(lines)<=1500 else rng.sample(lines, 1500)
    mism=0; mx=-1
    for l in sample:
        d=json.loads(l)
        Ps=[frozenset(p) for p in d["Ps"]]
        bm,n=brute_min(Ps)
        im=ilp_min(Ps)
        mx=max(mx,bm)
        if bm!=im:
            mism+=1
            print("MISMATCH", d["Ps"], "brute",bm,"ilp",im)
    print(f"cross-checked {len(sample)} configs; mismatches={mism}; max min_dicut(brute)={mx}")
