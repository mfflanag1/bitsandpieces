"""Exhaustive over the core config space for P_m: free hole-tail extra coords,
all g-partitions, g-tails minimal (=block).  Early-exit analyze. Reports whether
any config achieves min-dicut(H_m)>=3 AND 0 profile-chords.  (g-tail extra coords
probed separately.)"""
import itertools, sys, time

def part_iter(coll):
    coll=list(coll)
    if len(coll)==1: yield [coll];return
    f=coll[0]
    for sm in part_iter(coll[1:]):
        for i,ss in enumerate(sm): yield sm[:i]+[[f]+ss]+sm[i+1:]
        yield [[f]]+sm

def analyze_earlyfail(m, ap, n):
    """ap: list of (tailidx, headidx, label). Return (min_dicut, chords) but
    EARLY-EXIT returning (mc<3, None) as soon as a down-set with cut<3 is found
    (config fails condition A) -> caller skips. Otherwise full chord count."""
    def adj(i,k): d=(i-k)%m; return d==1 or d==m-1
    best=99; chords=0
    for mask in range(1,(1<<n)-1):
        ok=True
        for (ti,hi,lab) in ap:
            if (mask>>hi)&1 and not((mask>>ti)&1): ok=False;break
        if not ok: continue
        cnt=0; hs=[]
        for (ti,hi,lab) in ap:
            if ((mask>>ti)&1) and not((mask>>hi)&1):
                cnt+=1
                if lab[0]=='h': hs.append(lab[1])
        if cnt<best: best=cnt
        if best<3:
            return best, None   # fails A, skip
        if cnt==3:
            for a,b in itertools.combinations(hs,2):
                if not adj(a,b): chords+=1
    return best, chords

def build_ap(m, htmask, blocks, gtmask):
    arcs=[]
    for i in range(m):
        win=(1<<((i-1)%m))|(1<<i)
        arcs.append((htmask[i], htmask[i]&~win, ('h',i)))
    for bi,B in enumerate(blocks):
        bm=0
        for j in B: bm|=(1<<j)
        arcs.append((gtmask[bi], gtmask[bi]&~bm, ('g',)))
    nodes=sorted(set([a[0] for a in arcs]+[a[1] for a in arcs]))
    idx={x:i for i,x in enumerate(nodes)}
    ap=[(idx[t],idx[h],lab) for (t,h,lab) in arcs]
    return ap, len(nodes)

def run(m, gextra=False):
    t0=time.time()
    Zm=list(range(m))
    holeextra=[]
    for i in range(m):
        win={(i-1)%m,i}; free=[j for j in Zm if j not in win]
        holeextra.append(free)
    parts=[[list(b) for b in p] for p in part_iter(Zm)]
    feasible=[]; scanned=0; mindicut3=0
    # hole tail extra-coord choices: product over holes of subsets of its free coords
    holeopts=[]
    for i in range(m):
        free=holeextra[i]; opts=[]
        for r in range(len(free)+1):
            for e in itertools.combinations(free,r):
                mask=(1<<((i-1)%m))|(1<<i)
                for j in e: mask|=(1<<j)
                opts.append(mask)
        holeopts.append(opts)
    for blocks in parts:
        # g-tail options
        if gextra:
            gopts=[]
            for B in blocks:
                bm=0
                for j in B: bm|=(1<<j)
                free=[j for j in Zm if j not in B]; o=[]
                for r in range(len(free)+1):
                    for e in itertools.combinations(free,r):
                        mm=bm
                        for j in e: mm|=(1<<j)
                        o.append(mm)
                gopts.append(o)
            gtail_iter=itertools.product(*gopts)
        else:
            bms=[]
            for B in blocks:
                bm=0
                for j in B: bm|=(1<<j)
                bms.append(bm)
            gtail_iter=[tuple(bms)]
        for gtmask in gtail_iter:
            for htmask in itertools.product(*holeopts):
                scanned+=1
                ap,n=build_ap(m,htmask,blocks,gtmask)
                mc,ch=analyze_earlyfail(m,ap,n)
                if mc>=3:
                    mindicut3+=1
                    if ch==0:
                        feasible.append((htmask,blocks,gtmask))
    print(f"C_{m} core exhaust (gextra={gextra}): scanned={scanned} "
          f"min-dicut>=3 configs={mindicut3} FEASIBLE(min>=3&0chord)={len(feasible)} "
          f"time={time.time()-t0:.0f}s")
    if feasible:
        h,b,g=feasible[0]
        print("  FEASIBLE example:", [[j for j in range(m) if (h[i]>>j)&1] for i in range(m)], b,
              [[j for j in range(m) if (g[i]>>j)&1] for i in range(len(b))])
    return len(feasible)

if __name__=="__main__":
    m=int(sys.argv[1]); gextra=(len(sys.argv)>2 and sys.argv[2]=="gextra")
    run(m,gextra=gextra)
