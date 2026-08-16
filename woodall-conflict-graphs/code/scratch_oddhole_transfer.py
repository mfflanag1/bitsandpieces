"""Validate the P_m framework on REAL encoder realizers, and probe P_5/P_7
feasibility by randomized+local search.  Decides whether the profile reduction
transfers from C-bar-7 to odd holes."""
import itertools, random, sys
from oddhole_exact import OddHoleEncoder
from verifier import Digraph, min_dicut

def profiles(enc, mset, N, m):
    return {v: frozenset(j for j in range(m) if enc.p(v,j) in mset) for v in range(N)}

def build_Hm(D, prof, m):
    """Extract profile-changing arcs -> H_m (nodes, arcs with labels)."""
    arcs=[]; nodes=set()
    holes={}  # arc (u,w)->hole label if cv matches {i-1,i}
    for (u,w) in D.arcs:
        cv=prof[u]-prof[w]
        if len(cv)==0: continue  # auxiliary, profile-preserving
        # hole label if cv=={(i-1)%m,i}
        lab=('g',)
        for i in range(m):
            if cv==frozenset({(i-1)%m,i}):
                lab=('h',i); break
        arcs.append((prof[u],prof[w],lab)); nodes.add(prof[u]); nodes.add(prof[w])
    return sorted(nodes,key=lambda x:(len(x),sorted(x))), arcs

def analyze_Hm(m, nodes, arcs):
    idx={x:i for i,x in enumerate(nodes)}; n=len(nodes)
    ap=[(idx[t],idx[h],lab) for (t,h,lab) in arcs]
    def adjacent(i,k): d=(i-k)%m; return d==1 or d==m-1
    best=99; bad=False; badwitness=None
    for mask in range(1,(1<<n)-1):
        ok=True
        for (ti,hi,lab) in ap:
            if (mask>>hi)&1 and not((mask>>ti)&1): ok=False;break
        if not ok: continue
        leaving=[lab for (ti,hi,lab) in ap if ((mask>>ti)&1) and not((mask>>hi)&1)]
        cut=len(leaving)
        if cut<best: best=cut
        if cut==3:
            holes=[i for (typ,*rest) in leaving if typ=='h' for i in rest]
            for a,b in itertools.combinations(holes,2):
                if not adjacent(a,b):
                    bad=True; badwitness=(mask,holes)
    return best,bad,badwitness

def extract_realizer(m, N, induced):
    enc=OddHoleEncoder(m,N,symbreak=True)
    if induced:
        st,payload=enc.solve_eager_full(induced=True)
        if st!='SAT': return None
        D,hole_idx,hole_uw=payload
        # recover model set
        # re-solve to get mset (solve_eager_full didn't return it); use solve path
    # use solve() which returns mset
    enc2=OddHoleEncoder(m,N,symbreak=True)
    st,rnd,payload=enc2.solve(eager_tau=True, check_induced=induced, max_rounds=3000, time_budget=120)
    if st!='SAT': return (st,None)
    D,hole_idx,hole_uw,mset=payload
    prof=profiles(enc2,mset,N,m)
    return (st,(D,prof))

# ---- randomized P_m feasibility search (find config with min-dicut>=3 & no chord) ----
def partitions(coll):
    coll=list(coll)
    if len(coll)==1: yield [coll]; return
    f=coll[0]
    for sm in partitions(coll[1:]):
        for i,ss in enumerate(sm): yield sm[:i]+[[f]+ss]+sm[i+1:]
        yield [[f]]+sm

def random_config(m, rng):
    Zm=list(range(m))
    holetails=[]
    for i in range(m):
        win={(i-1)%m,i}; free=[j for j in Zm if j not in win]
        extra=[j for j in free if rng.random()<0.5]
        holetails.append(frozenset(win)|frozenset(extra))
    part=rng.choice(list(partitions(Zm)))
    blocks=[frozenset(b) for b in part]
    gtails=[]
    for B in blocks:
        free=[j for j in Zm if j not in B]
        extra=[j for j in free if rng.random()<0.5]
        gtails.append(frozenset(B)|frozenset(extra))
    return holetails,blocks,gtails

def config_to_Hm(m,holetails,blocks,gtails):
    arcs=[];nodes=set()
    for i in range(m):
        A=holetails[i];win={(i-1)%m,i};head=frozenset(A-win)
        arcs.append((A,head,('h',i)));nodes.add(A);nodes.add(head)
    for bi,B in enumerate(blocks):
        G=gtails[bi];head=frozenset(G-set(B))
        arcs.append((G,head,('g',)));nodes.add(G);nodes.add(head)
    return sorted(nodes,key=lambda x:(len(x),sorted(x))),arcs

def random_search_Pm(m, iters, seed=0):
    rng=random.Random(seed); best=None
    for _ in range(iters):
        ht,bl,gt=random_config(m,rng)
        nodes,arcs=config_to_Hm(m,ht,bl,gt)
        mc,bad,_=analyze_Hm(m,nodes,arcs)
        if mc>=3 and not bad:
            return ('FEASIBLE',(ht,bl,gt,mc))
        if best is None or mc>best[0]:
            best=(mc,bad)
    return ('none-found',best)

if __name__=="__main__":
    mode=sys.argv[1] if len(sys.argv)>1 else "all"
    if mode in ("c6","all"):
        print("=== C6 induced realizer (positive control) ===")
        r=extract_realizer(6,6,induced=True)
        if r and r[0]=='SAT':
            D,prof=r[1]
            nodes,arcs=build_Hm(D,prof,6)
            mc,bad,_=analyze_Hm(6,nodes,arcs)
            print(f"  realizer found. H_6: nodes={len(nodes)} arcs={len(arcs)} min-dicut={mc} profile-chord={bad}")
            print(f"  P_6 accepts (min-dicut>=3 & no profile-chord)? {mc>=3 and not bad}")
        else: print("  no realizer:",r)
    if mode in ("c5struct","all"):
        print("=== C5 chorded structure realizer (chords allowed) ===")
        r=extract_realizer(5,8,induced=False)
        if r and r[0]=='SAT':
            D,prof=r[1]
            nodes,arcs=build_Hm(D,prof,5)
            mc,bad,bw=analyze_Hm(5,nodes,arcs)
            print(f"  chorded realizer. H_5: nodes={len(nodes)} arcs={len(arcs)} min-dicut={mc} profile-chord={bad}")
        else: print("  no chorded realizer:",r)
    if mode in ("p5","all"):
        print("=== randomized P_5 feasibility probe ===")
        res=random_search_Pm(5, 300000, seed=1)
        print("  ",res[0], res[1] if res[0]=='FEASIBLE' else f"best(min-dicut,chord)={res[1]}")
    if mode=="p7":
        print("=== randomized P_7 feasibility probe ===")
        res=random_search_Pm(7, 200000, seed=1)
        print("  ",res[0], res[1] if res[0]=='FEASIBLE' else f"best(min-dicut,chord)={res[1]}")
