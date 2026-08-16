"""Guard against a symmetry-breaking bug causing spurious UNSAT: rerun the C5
profile-relaxation with symbreak OFF at small N; must match the symbreak-ON verdict."""
import itertools, sys, time
from pysat.solvers import Glucose3
from oddhole_exact import OddHoleEncoder

def solve(m, N, symbreak, budget=200):
    enc = OddHoleEncoder(m, N, symbreak=symbreak)
    solver = Glucose3()
    for c in enc.clauses: solver.add_clause(c)
    def adj(i,k): d=(i-k)%m; return d==1 or d==m-1
    t0=time.time(); rounds=0
    while True:
        rounds+=1
        if time.time()-t0>budget: return ('TIMEOUT',rounds)
        if not solver.solve(): return ('UNSAT',rounds)
        model=solver.get_model(); mset=set(l for l in model if l>0)
        D,_,hole_idx,hole_uw=enc.model_to_dag(model)
        prof={v:frozenset(j for j in range(m) if enc.p(v,j) in mset) for v in range(N)}
        hlab={hole_uw[i]:i for i in range(m) if hole_uw[i] is not None}
        arcs=[]
        for (u,w) in D.arcs:
            cv=prof[u]-prof[w]
            if not cv: continue
            arcs.append((prof[u],prof[w],('h',hlab[(u,w)]) if (u,w) in hlab else ('g',)))
        nodes=sorted(set([a[0] for a in arcs]+[a[1] for a in arcs])); idx={x:i for i,x in enumerate(nodes)}; n=len(nodes)
        ap=[(idx[t],idx[h],lab) for (t,h,lab) in arcs]
        tv=set(); cvs=set()
        for mask in range(1,(1<<n)-1):
            ok=True
            for (ti,hi,lab) in ap:
                if (mask>>hi)&1 and not((mask>>ti)&1): ok=False;break
            if not ok: continue
            leaving=[lab for (ti,hi,lab) in ap if ((mask>>ti)&1) and not((mask>>hi)&1)]
            c=len(leaving)
            Bset=set(nodes[i] for i in range(n) if (mask>>i)&1)
            X=frozenset(v for v in range(N) if prof[v] in Bset)
            if not (0<len(X)<N): continue
            if c<3: tv.add(X)
            if c==3:
                hs=[lab[1] for lab in leaving if lab[0]=='h']
                for a,b in itertools.combinations(hs,2):
                    if not adj(a,b): cvs.add((X,a,b))
        if not tv and not cvs: return ('SAT',rounds)
        for X in tv:
            for cl in enc._tau_clauses(X): solver.add_clause(cl)
        for (X,i,k) in cvs:
            for cl in enc._induced_clauses(X,i,k): solver.add_clause(cl)

if __name__=="__main__":
    m=5
    for N in [7,8,9]:
        t0=time.time(); st,rnd=solve(m,N,symbreak=False,budget=400)
        print(f"C5 N={N} symbreak=OFF: {st} (rounds={rnd}, {time.time()-t0:.0f}s)",flush=True)
