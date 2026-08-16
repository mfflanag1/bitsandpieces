"""Decisive transfer test: run the odd-hole encoder but enforce tau=3 and
inducedness ONLY through PROFILE-DEFINED down-sets X_B = {v: pi(v) in B} for B a
down-set of the profile digraph H_m.  (CEGAR that adds a violation clause only
when the witness down-set is profile-defined.)

If this profile-relaxation is UNSAT wherever the full problem is UNSAT, the profile
reduction CAPTURES the odd-hole obstruction (transfer succeeds).  If it goes SAT
(like the end-degree relaxation leaked at N=9), the obstruction is genuinely
non-profile-definable (transfer fails) -> report exactly that.
"""
import itertools, sys, time
from pysat.solvers import Glucose3
from oddhole_exact import OddHoleEncoder
from verifier import Digraph

def analyze_Hm_witnesses(m, prof, N):
    """Build H_m from profiles; return (min_dicut, tau_witness_Xset,
    chord_witness (Xset,i,k) or None). Xset are vertex sets (profile-defined)."""
    # profile-changing arcs among realized profiles
    profs=set(prof.values())
    # We need the actual arcs of D; caller passes them. Here we take arcs implicitly
    raise NotImplementedError

def solve_profile_relax(m, N, max_rounds=4000, time_budget=300, verbose=False):
    enc=OddHoleEncoder(m,N,symbreak=True)
    solver=Glucose3()
    for c in enc.clauses: solver.add_clause(c)
    def adj(i,k): d=(i-k)%m; return d==1 or d==m-1
    t0=time.time(); rounds=0
    while True:
        rounds+=1
        if time.time()-t0>time_budget: return ('TIMEOUT',rounds)
        if rounds>max_rounds: return ('MAXROUNDS',rounds)
        if not solver.solve(): return ('UNSAT',rounds)
        model=solver.get_model(); mset=set(l for l in model if l>0)
        D,_,hole_idx,hole_uw=enc.model_to_dag(model)
        prof={v:frozenset(j for j in range(m) if enc.p(v,j) in mset) for v in range(N)}
        # designated hole arcs (by he selector), NOT by cross-vector shape:
        # a g-arc may coincidentally have a window-shaped cross-vector.
        hole_arc_label={hole_uw[i]: i for i in range(m) if hole_uw[i] is not None}
        # build H_m: profile-changing arcs
        arcs=[]
        for (u,w) in D.arcs:
            cv=prof[u]-prof[w]
            if not cv: continue
            if (u,w) in hole_arc_label:
                lab=('h', hole_arc_label[(u,w)])
            else:
                lab=('g',)
            arcs.append((prof[u],prof[w],lab))
        nodes=sorted(set([a[0] for a in arcs]+[a[1] for a in arcs]))
        idx={x:i for i,x in enumerate(nodes)}; n=len(nodes)
        ap=[(idx[t],idx[h],lab) for (t,h,lab) in arcs]
        # BATCH: collect ALL profile-defined down-sets violating tau or inducedness
        tau_viols=set(); chord_viols=set()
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
            if c<3:
                tau_viols.add(X)
            if c==3:
                hs=[lab[1] for lab in leaving if lab[0]=='h']
                for a,b in itertools.combinations(hs,2):
                    if not adj(a,b): chord_viols.add((X,a,b))
        if not tau_viols and not chord_viols:
            return ('SAT',rounds)   # P_m feasible at this N
        for X in tau_viols:
            for cl in enc._tau_clauses(X): solver.add_clause(cl)
        for (X,i,k) in chord_viols:
            for cl in enc._induced_clauses(X,i,k): solver.add_clause(cl)

if __name__=="__main__":
    m=int(sys.argv[1]); lo=int(sys.argv[2]); hi=int(sys.argv[3])
    for N in range(lo,hi+1):
        t0=time.time()
        st,rnd=solve_profile_relax(m,N,time_budget=240)
        print(f"C_{m} profile-relaxation N={N}: {st} (rounds={rnd}, {time.time()-t0:.0f}s)",flush=True)
