"""
Transfer test: the finite profile-reduction necessary condition P_m for induced C_m.

Model (oddhole_exact.py): profiles subseteq Z_m; hole arc e_i has cross-vector
{i-1,i}; cut-exactness |delta^+(S_j)|=3 forces total non-hole coordinate-crossing
= m, so the non-hole profile-changing arcs ("g-arcs") are FINITE: they partition
Z_m (each coord j crossed by exactly one g-arc, plus holes e_j,e_{j+1}).

A config = (hole tail profiles A_i >= {i-1,i}) + (partition of Z_m into g-blocks)
+ (g tail profiles G_B >= B).  Build the finite profile digraph H_m:
   nodes = distinct profiles; arcs = {(A_i, A_i\{i-1,i})}_i  U  {(G_B, G_B\B)}_B.
Reduction Lemma (same proof as C-bar-7): min-dicut(D) <= min-dicut(H_m), and every
profile-defined chord of D is a down-set of H_m of cut 3 carrying 2 non-adjacent
holes.  NECESSARY condition P_m for a realization:
   (A) min-dicut(H_m) >= 3, and
   (B) no down-set of H_m has cut exactly 3 carrying two NON-ADJACENT hole arcs.
If P_m is INFEASIBLE  => induced C_m unrealizable for all N (transfer succeeds).
If P_m is FEASIBLE    => reduction too weak (interior non-profile down-sets needed).

C_6 (even) must be FEASIBLE (positive control: L(K33) realizes).
C_5, C_7 (odd): the real problem is UNSAT (encoder) -> if P_m FEASIBLE, transfer fails.
"""
import itertools, sys

def partitions(collection):
    collection=list(collection)
    if len(collection)==1:
        yield [collection]; return
    first=collection[0]
    for smaller in partitions(collection[1:]):
        for i,subset in enumerate(smaller):
            yield smaller[:i]+[[first]+subset]+smaller[i+1:]
        yield [[first]]+smaller

def build_H(m, holetails, gblocks, gtails):
    """holetails[i]=frozenset tail of hole i (>= {i-1,i}); gblocks list of frozenset
    (partition of Z_m); gtails[b]=frozenset tail of g-block b (>= gblocks[b]).
    Returns nodes(list), arcs list of (tail,head,label) label='h{i}' or 'g'."""
    arcs=[]; nodes=set()
    for i in range(m):
        A=holetails[i]; win={(i-1)%m,i}
        head=frozenset(A-win)
        arcs.append((A,head,('h',i))); nodes.add(A); nodes.add(head)
    for bi,B in enumerate(gblocks):
        G=gtails[bi]; head=frozenset(G-set(B))
        arcs.append((G,head,('g',bi))); nodes.add(G); nodes.add(head)
    return sorted(nodes,key=lambda x:(len(x),sorted(x))), arcs

def analyze_H(m, nodes, arcs):
    """Return (min_dicut, has_bad_chord). Enumerate down-sets (up-closed families
    of profiles restricted to nodes)."""
    idx={x:i for i,x in enumerate(nodes)}; n=len(nodes)
    ap=[(idx[t],idx[h],lab) for (t,h,lab) in arcs]
    def adjacent(i,k): d=(i-k)%m; return d==1 or d==m-1
    best=99; bad_chord=False
    for mask in range(1,(1<<n)-1):
        # down-set: for each arc, head in => tail in
        ok=True
        for (ti,hi,lab) in ap:
            if (mask>>hi)&1 and not((mask>>ti)&1): ok=False;break
        if not ok: continue
        leaving=[lab for (ti,hi,lab) in ap if ((mask>>ti)&1) and not((mask>>hi)&1)]
        cut=len(leaving)
        if cut<best: best=cut
        if cut==3:
            holes=[i for (typ,i) in leaving if typ=='h']
            for a,b in itertools.combinations(holes,2):
                if not adjacent(a,b): bad_chord=True
    return best, bad_chord

def search_Pm(m, verbose=False, find_one=True):
    """Enumerate configs; return a feasible one (A & B) if any, else None."""
    Zm=list(range(m))
    holetail_opts=[]
    for i in range(m):
        win={(i-1)%m,i}; free=[j for j in Zm if j not in win]
        opts=[frozenset(win)|frozenset(e) for r in range(len(free)+1) for e in itertools.combinations(free,r)]
        holetail_opts.append(opts)
    parts=list(partitions(Zm))
    count=0; feasible=None
    for part in parts:
        blocks=[frozenset(b) for b in part]
        # g tail options per block
        gtail_opts=[]
        for B in blocks:
            free=[j for j in Zm if j not in B]
            gtail_opts.append([frozenset(B)|frozenset(e) for r in range(len(free)+1) for e in itertools.combinations(free,r)])
        for holetails in itertools.product(*holetail_opts):
            for gtails in itertools.product(*gtail_opts):
                count+=1
                nodes,arcs=build_H(m,holetails,list(blocks),list(gtails))
                mc,bad=analyze_H(m,nodes,arcs)
                if mc>=3 and not bad:
                    feasible=(holetails,blocks,gtails,mc)
                    if find_one:
                        return feasible,count
    return feasible,count

if __name__=="__main__":
    m=int(sys.argv[1]) if len(sys.argv)>1 else 6
    res,count=search_Pm(m,find_one=True)
    print(f"C_{m}: P_{m} feasibility search over {count} configs (or until first found)")
    if res:
        holetails,blocks,gtails,mc=res
        print(f"  FEASIBLE: min-dicut={mc}")
        print("  hole tails:",[sorted(a) for a in holetails])
        print("  g-blocks:",[sorted(b) for b in blocks])
        print("  g-tails:",[sorted(g) for g in gtails])
    else:
        print(f"  INFEASIBLE: no config with min-dicut>=3 AND no profile-chord")
        print(f"  => induced C_{m} unrealizable for ALL N (profile reduction transfers)")
