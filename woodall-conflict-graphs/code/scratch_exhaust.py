"""
Exhaustive search for the MAX over all configs of min_dicut(H), using:
 - integer bitmask profiles
 - cyclic symmetry: canonical rotation representative (config's rotation orbit min)
 - weak-connectivity prefilter (disconnected => min_dicut 0)
 - exact min_dicut via minimum nontrivial closed set (brute over distinct nodes,
   but distinct-node count is small).
Reports the maximum min_dicut(H) and example witnessing configs.
"""
import itertools, sys

def win(s):
    return ((1 << (s%7)) | (1 << ((s+1)%7)) | (1 << ((s+2)%7)))
WIN = [win(s) for s in range(7)]
FREE = [[j for j in range(7) if not (WIN[s]>>j)&1] for s in range(7)]
# 16 P-options per s as bitmasks
POPT = []
for s in range(7):
    opts = []
    fc = FREE[s]
    for r in range(len(fc)+1):
        for extra in itertools.combinations(fc, r):
            m = WIN[s]
            for j in extra: m |= (1<<j)
            opts.append(m)
    POPT.append(opts)  # 16 masks each

def rotate_mask(m, r):
    # rotate bits of a 7-bit mask by r (j -> (j+r)%7)
    out = 0
    for j in range(7):
        if (m>>j)&1:
            out |= 1 << ((j+r)%7)
    return out

def config_key(Ps):
    # canonical: min over 7 rotations of the tuple (rotated Ps rotated in index too)
    best = None
    for r in range(7):
        # rotation r sends drop s -> drop s+r, coord j -> j+r
        rot = tuple(rotate_mask(Ps[(s-r)%7], r) for s in range(7))
        if best is None or rot < best:
            best = rot
    return best

def min_dicut_H(Ps):
    # nodes: distinct profiles among P_s and Q_s=P_s & ~WIN[s]
    arcs = []
    nodes = set()
    for s in range(7):
        P = Ps[s]; Q = P & ~WIN[s] & 0x7f
        arcs.append((P,Q)); nodes.add(P); nodes.add(Q)
    node_list = list(nodes)
    idx = {x:i for i,x in enumerate(node_list)}
    n = len(node_list)
    ap = [(idx[P], idx[Q]) for (P,Q) in arcs]
    # weak connectivity of arc endpoints (union-find)
    parent = list(range(n))
    def find(x):
        while parent[x]!=x:
            parent[x]=parent[parent[x]]; x=parent[x]
        return x
    for (pi,qi) in ap:
        parent[find(pi)]=find(qi)
    roots = set(find(i) for i in range(n))
    if len(roots) > 1:
        return 0, None  # disconnected -> cut-0 down-set exists
    best=None; bestmask=None
    for mask in range(1, (1<<n)-1):
        ok=True
        for (pi,qi) in ap:
            if (mask>>qi)&1 and not ((mask>>pi)&1):
                ok=False; break
        if not ok: continue
        cut=0
        for (pi,qi) in ap:
            if ((mask>>pi)&1) and not ((mask>>qi)&1):
                cut+=1
        if best is None or cut<best:
            best=cut; bestmask=mask
            if best==0: break
    return best, bestmask

def profiles_str(m):
    return sorted(j for j in range(7) if (m>>j)&1)

if __name__ == "__main__":
    # enumerate with cyclic symmetry: only process canonical configs.
    worst=-1; examples=[]
    count=0; canon=0
    # To cut work, iterate all 16^7 but skip non-canonical quickly.
    # 16^7 = 268M; canonical check is 7 rotations. We instead fix drop0 by
    # requiring the tuple equals its canonical key.
    idxs = range(16)
    seen_progress=0
    for combo in itertools.product(range(16), repeat=7):
        count+=1
        Ps = tuple(POPT[s][combo[s]] for s in range(7))
        # canonical filter
        if config_key(Ps) != Ps:
            continue
        canon+=1
        mc, bm = min_dicut_H(Ps)
        if mc>worst:
            worst=mc
            examples=[(Ps,bm,mc)]
            print(f"[new max] min_dicut(H)={mc}  Ps={[profiles_str(p) for p in Ps]}", flush=True)
        elif mc==worst and len(examples)<5:
            examples.append((Ps,bm,mc))
        if count % 20000000 == 0:
            print(f"  ... {count/1e6:.0f}M scanned, {canon} canonical, current max={worst}", flush=True)
    print("TOTAL scanned", count, "canonical", canon)
    print("MAX min_dicut(H) over ALL configs =", worst)
