"""Machine-check the CORE REDUCTION LEMMA on genuine profile-DAGs:
   For any DAG D realizing the C-bar-7 profile structure, build the profile
   digraph H from the 7 hole-arc endpoints, then  min_dicut(D) <= min_dicut(H),
   and the H-witness down-set lifts to a D down-set of equal cut.
Generate many valid profile DAGs by solving the base encoder (profile structure
only; tau relaxed) with random blocking to diversify."""
import random
from pysat.solvers import Glucose3
from c7_exact import ExactEncoder, cbar7_family
from verifier import Digraph, min_dicut, sources, dicut_arcs

m,r,cuts = cbar7_family()
WIN=[frozenset({s,(s+1)%7,(s+2)%7}) for s in range(7)]

def profiles(enc, mset, N):
    return {v: frozenset(j for j in range(r) if enc.p(v,j) in mset) for v in range(N)}

def build_H(D, prof):
    """From DAG D and profiles, extract hole arcs and build H = (nodes, arcs)."""
    arcs=[]; nodes=set()
    for (u,w) in D.arcs:
        cv = prof[u]-prof[w]
        if len(cv)==0:  # auxiliary
            continue
        P=prof[u]; Q=prof[w]
        arcs.append((P,Q)); nodes.add(P); nodes.add(Q)
    return sorted(nodes,key=lambda x:(len(x),sorted(x))), arcs

def min_dicut_H(nodes, arcs):
    nl=list(nodes); idx={x:i for i,x in enumerate(nl)}; n=len(nl)
    ap=[(idx[P],idx[Q]) for (P,Q) in arcs]
    best=None;bestmask=None
    for mask in range(1,(1<<n)-1):
        ok=True
        for (pi,qi) in ap:
            if (mask>>qi)&1 and not((mask>>pi)&1): ok=False;break
        if not ok: continue
        cut=sum(1 for (pi,qi) in ap if ((mask>>pi)&1) and not((mask>>qi)&1))
        if best is None or cut<best: best=cut;bestmask=mask
    B=frozenset(nl[i] for i in range(n) if (bestmask>>i)&1)
    return best,B

def check_one(N, seed):
    enc=ExactEncoder(m,r,cuts,N,allow_multi=False,symbreak=True)
    solver=Glucose3()
    for c in enc.clauses: solver.add_clause(c)
    # random polarity via random assumptions won't work directly; just solve then
    # block and reshuffle a few times using random unit assumptions on some arcs.
    rnd=random.Random(seed)
    assumptions=[]
    # random preferences: force some random arc variables
    for _ in range(3):
        u=rnd.randrange(N); w=rnd.randrange(N)
        if u<w: assumptions.append(enc.arc(u,w) * rnd.choice([1,-1]))
    sat=solver.solve(assumptions=assumptions)
    if not sat:
        sat=solver.solve()
    if not sat:
        solver.delete(); return None
    model=solver.get_model(); solver.delete()
    mset=set(l for l in model if l>0)
    D,_=enc.model_to_dag(model)
    prof=profiles(enc,mset,N)
    # verify profile structure validity: every arc cross-vector empty or a window
    for (u,w) in D.arcs:
        cv=prof[u]-prof[w]
        assert prof[w]<=prof[u], "monotone fail"
        assert len(cv)==0 or cv in WIN, f"bad cross-vector {cv}"
    tauD,witD=min_dicut(D)
    nodes,arcs=build_H(D,prof)
    if len(arcs)!=7:
        return ('skip',)  # not all windows distinct arcs (shouldn't happen)
    mcH,B=min_dicut_H(nodes,arcs)
    # lift B to D down-set
    X=frozenset(v for v in range(N) if prof[v] in B)
    # verify X is a down-set of D and its cut equals mcH
    enter=[(u,w) for (u,w) in D.arcs if w in X and u not in X]
    leave=[(u,w) for (u,w) in D.arcs if u in X and w not in X]
    downset_ok = (len(enter)==0)
    liftcut = len(leave)
    ok = (tauD <= mcH) and downset_ok and (liftcut==mcH) and (0<len(X)<N)
    return (tauD, mcH, liftcut, downset_ok, ok)

if __name__=="__main__":
    random.seed(0)
    results=[]
    fails=0
    for N in range(8,17):
        for seed in range(40):
            res=check_one(N,seed*131+N)
            if res is None or res[0]=='skip': continue
            tauD,mcH,liftcut,ds_ok,ok=res
            results.append(res)
            if not ok:
                fails+=1
                print(f"FAIL N={N} seed={seed}: tauD={tauD} mcH={mcH} lift={liftcut} downset={ds_ok}")
    print(f"\nchecked {len(results)} profile-DAGs across N=8..16")
    print(f"violations of (tauD<=mcH & lift==mcH & downset): {fails}")
    # show sample
    from collections import Counter
    c=Counter((r[0],r[1]) for r in results)
    print("distribution (min_dicut(D), min_dicut(H)):", dict(c))
