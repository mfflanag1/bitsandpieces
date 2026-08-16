"""Fast decision-oriented search for P_m feasibility (min-dicut(H_m)>=3 AND no
profile-chord).  If found -> reduction does NOT transfer.  If best achievable is
min-dicut>=3 but always with >=1 chord (or min-dicut<3 whenever chord-free),
that's evidence the profile reduction is too weak for odd m."""
import itertools, random, sys

def part_iter(coll):
    coll=list(coll)
    if len(coll)==1: yield [coll]; return
    f=coll[0]
    for sm in part_iter(coll[1:]):
        for i,ss in enumerate(sm): yield sm[:i]+[[f]+ss]+sm[i+1:]
        yield [[f]]+sm

def analyze(m, arcs):
    """arcs: list (tail:int-mask, head:int-mask, label). Returns (min_dicut, chords)
    over down-sets of the profile digraph. Early structure but full for chords."""
    nodes=sorted(set([a[0] for a in arcs]+[a[1] for a in arcs]))
    idx={x:i for i,x in enumerate(nodes)}; n=len(nodes)
    ap=[(idx[t],idx[h],lab) for (t,h,lab) in arcs]
    def adj(i,k): d=(i-k)%m; return d==1 or d==m-1
    best=99; chords=0
    for mask in range(1,(1<<n)-1):
        ok=True
        for (ti,hi,lab) in ap:
            if (mask>>hi)&1 and not((mask>>ti)&1): ok=False;break
        if not ok: continue
        leaving=[lab for (ti,hi,lab) in ap if ((mask>>ti)&1) and not((mask>>hi)&1)]
        c=len(leaving)
        if c<best: best=c
        if c==3:
            holes=[lab[1] for lab in leaving if lab[0]=='h']
            for a,b in itertools.combinations(holes,2):
                if not adj(a,b): chords+=1
    return best,chords

def cfg_arcs(m, htmask, blocks, gtmask):
    arcs=[]
    for i in range(m):
        win=(1<<((i-1)%m))|(1<<i)
        arcs.append((htmask[i], htmask[i]&~win, ('h',i)))
    for bi,B in enumerate(blocks):
        bm=0
        for j in B: bm|=(1<<j)
        arcs.append((gtmask[bi], gtmask[bi]&~bm, ('g',)))
    return arcs

def rand_cfg(m,allparts,rng):
    htmask=[]
    for i in range(m):
        win=(1<<((i-1)%m))|(1<<i); mask=win
        for j in range(m):
            if not (win>>j)&1 and rng.random()<0.5: mask|=(1<<j)
        htmask.append(mask)
    blocks=rng.choice(allparts)
    gtmask=[]
    for B in blocks:
        bm=0
        for j in B: bm|=(1<<j)
        mask=bm
        for j in range(m):
            if not (bm>>j)&1 and rng.random()<0.5: mask|=(1<<j)
        gtmask.append(mask)
    return [htmask,blocks,gtmask]

def score(m,cfg):
    arcs=cfg_arcs(m,cfg[0],cfg[1],cfg[2])
    mc,ch=analyze(m,arcs)
    return (min(mc,3),-ch),mc,ch

def neighbors(m,cfg,allparts):
    htmask,blocks,gtmask=cfg
    out=[]
    for i in range(m):
        win=(1<<((i-1)%m))|(1<<i)
        for j in range(m):
            if (win>>j)&1: continue
            nm=htmask[:]; nm[i]^=(1<<j); out.append([nm,blocks,gtmask[:]])
    for bi,B in enumerate(blocks):
        bm=0
        for j in B: bm|=(1<<j)
        for j in range(m):
            if (bm>>j)&1: continue
            nm=gtmask[:]; nm[bi]^=(1<<j); out.append([htmask[:],blocks,nm])
    for p in allparts:
        gt=[]
        for B in p:
            bm=0
            for j in B: bm|=(1<<j)
            gt.append(bm)
        out.append([htmask[:],p,gt])
    return out

def run(m, restarts, seed=0):
    allparts=[[list(b) for b in p] for p in part_iter(list(range(m)))]
    rng=random.Random(seed); bestsc=None; bestinfo=None
    for r in range(restarts):
        cfg=rand_cfg(m,allparts,rng)
        sc,mc,ch=score(m,cfg)
        imp=True
        while imp:
            imp=False
            for nb in neighbors(m,cfg,allparts):
                s2,mc2,ch2=score(m,nb)
                if s2>sc: sc=s2;cfg=nb;mc,ch=mc2,ch2;imp=True
        if bestsc is None or sc>bestsc:
            bestsc=sc; bestinfo=(mc,ch,cfg)
            print(f"  [r{r}] best min-dicut={mc} chords={ch}",flush=True)
        if mc>=3 and ch==0:
            print("  *** P_%d FEASIBLE (min-dicut>=3, 0 profile-chords) ***"%m,flush=True)
            print("   hole tails:",[[j for j in range(m) if (cfg[0][i]>>j)&1] for i in range(m)])
            print("   blocks:",cfg[1]," g-tails:",[[j for j in range(m) if (cfg[2][bi]>>j)&1] for bi in range(len(cfg[1]))])
            return True
    print(f"  P_{m}: best achievable (min-dicut,chords)=({bestinfo[0]},{bestinfo[1]}); NO feasible config found in {restarts} restarts")
    return False

if __name__=="__main__":
    m=int(sys.argv[1]); restarts=int(sys.argv[2]) if len(sys.argv)>2 else 2000
    print(f"=== P_{m} feasibility search ({restarts} restarts) ===")
    run(m,restarts,seed=int(sys.argv[3]) if len(sys.argv)>3 else 0)
