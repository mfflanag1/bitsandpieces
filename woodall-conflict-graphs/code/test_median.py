"""
Test the MEDIAN construction for H1: for a conflict-graph triangle {a,b,c} with
pairwise tight down-sets A (>= a,b), B (>= a,c), K (>= b,c), the median
   m = (A&B) | (B&K) | (A&K)                 [ = (A|B)&(B|K)&(A|K) in distrib. L ]
is a down-set with delta+(m) EXACTLY {a,b,c}.

We check, for EVERY triangle and EVERY choice of the three realizers:
  - m nontrivial
  - {a,b,c} subset of delta+(m)   (the provable easy direction)
  - delta+(m) == {a,b,c}          (the full claim; needs w(m)<=3)
Report any failure of the full claim, and whether the subset direction ever fails.
"""
import sys, itertools
from collections import Counter
from verifier import Digraph, min_dicut, all_dicuts, sources
from tau3_theory import cut_size_profile, conflict_graph_size3

def cutset(D,S):
    return frozenset(i for i,(u,v) in enumerate(D.arcs) if u in S and v not in S)

def run(nmax):
    tri=0; subset_fail=0; exact_fail=0; trivial=0; checked_triples=0
    fail_ex=[]
    for n in range(4,nmax+1):
        slots=[(i,j) for i in range(n) for j in range(i+1,n)]
        for mask in range(1<<len(slots)):
            arcs=[slots[k] for k in range(len(slots)) if (mask>>k)&1]
            if len(arcs)<3: continue
            D=Digraph(n,arcs)
            tau,_=min_dicut(D)
            if tau==float('inf') or tau!=3: continue
            dc=all_dicuts(D); prof,mins=cut_size_profile(D,dc)
            V,adj,_=conflict_graph_size3(mins)
            if len(V)<3: continue
            tights=[(cutset(D,set(S)),set(S)) for S in sources(D) if len(cutset(D,set(S)))==3]
            for a,b,c in itertools.combinations(list(V),3):
                if not (b in adj[a] and c in adj[a] and c in adj[b]): continue
                tri+=1
                SAs=[S for (C,S) in tights if a in C and b in C]
                SBs=[S for (C,S) in tights if a in C and c in C]
                SKs=[S for (C,S) in tights if b in C and c in C]
                target=frozenset((a,b,c))
                for A in SAs:
                    for B in SBs:
                        for K in SKs:
                            checked_triples+=1
                            m=(A&B)|(B&K)|(A&K)
                            if not (0<len(m)<n):
                                trivial+=1; continue
                            cm=cutset(D,m)
                            if not target<=cm:
                                subset_fail+=1
                                if len(fail_ex)<5: fail_ex.append(('SUBSET',n,arcs,(a,b,c)))
                            if cm!=target:
                                exact_fail+=1
                                if len(fail_ex)<5: fail_ex.append(('EXACT',n,arcs,(a,b,c),sorted(cm)))
    print(f"n<= {nmax}: triangles={tri}, realizer-triples checked={checked_triples}")
    print(f"  median trivial (empty/full): {trivial}")
    print(f"  SUBSET {{a,b,c}}<=cut(median) FAILURES: {subset_fail}")
    print(f"  EXACT  cut(median)=={{a,b,c}} FAILURES:  {exact_fail}")
    for e in fail_ex: print("   ",e)

if __name__=='__main__':
    run(int(sys.argv[1]) if len(sys.argv)>1 else 6)
