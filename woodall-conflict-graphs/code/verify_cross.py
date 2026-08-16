"""
Verify the CONSECUTIVE-CROSS LEMMA computationally over all tau=3 DAGs n<=NMAX:

  For any two DISTINCT tight (size-3) dicuts C=delta+(A), C'=delta+(B) that share
  at least one arc, the down-sets A,B CROSS nontrivially:
      A ∩ B != empty   and   A ∪ B != V.
  Consequently (Closure Corollary) delta+(A∩B) and delta+(A∪B) are also tight.

We also record the "resolution type" for pairs sharing EXACTLY one arc e:
  - comparable  (A⊂B or B⊂A)
  - chord/merge (meet or join cut = the two non-e arcs of the SAME original -> impossible)
  - mixing      (meet,join cuts are two NEW size-3 cuts, each with e + one arc from each original)
and for pairs sharing >=2 arcs: must be comparable (collapse).

Counts violations (should be 0) and tallies resolution types.
"""
import sys, itertools
from collections import Counter
from verifier import Digraph, min_dicut, all_dicuts, sources, dicut_arcs
from tau3_theory import cut_size_profile

def down_from_cut(D, allsrc, cutfrozen):
    # find a source S whose dicut == cutfrozen
    for S in allsrc:
        if frozenset(dicut_arcs(D,S))==cutfrozen:
            return S
    return None

def run(nmax):
    viol_cross=0; checked_pairs=0
    types=Counter()
    closure_viol=0
    for n in range(4,nmax+1):
        slots=[(i,j) for i in range(n) for j in range(i+1,n)]
        for mask in range(1<<len(slots)):
            arcs=[slots[k] for k in range(len(slots)) if (mask>>k)&1]
            if len(arcs)<3: continue
            D=Digraph(n,arcs)
            tau,_=min_dicut(D)
            if tau==float('inf') or tau!=3: continue
            dc=all_dicuts(D); prof,mins=cut_size_profile(D,dc)
            tights=[C for C in mins if len(C)==3]
            if len(tights)<2: continue
            allsrc=list(sources(D))
            # map each tight cut to a source (down-set) realizing it
            cut2S={}
            for S in allsrc:
                c=frozenset(dicut_arcs(D,S))
                if len(c)==3 and c in set(tights) and c not in cut2S:
                    cut2S[c]=set(S)
            for C1,C2 in itertools.combinations(tights,2):
                if not (C1 & C2): continue   # share >=1 arc
                A=cut2S.get(C1); B=cut2S.get(C2)
                if A is None or B is None: continue
                checked_pairs+=1
                meet=A&B; join=A|B
                nontriv_meet = len(meet)>0
                nontriv_join = len(join)<n
                if not (nontriv_meet and nontriv_join):
                    viol_cross+=1
                    if viol_cross<=5:
                        print(f"CROSS VIOLATION n={n} arcs={arcs} C1={sorted(C1)} C2={sorted(C2)} meet={meet} join={join}")
                    continue
                # closure: cut sizes of meet,join must be 3
                cm=len([1 for i,(u,v) in enumerate(D.arcs) if u in meet and v not in meet])
                cj=len([1 for i,(u,v) in enumerate(D.arcs) if u in join and v not in join])
                if cm!=3 or cj!=3:
                    closure_viol+=1
                    if closure_viol<=5:
                        print(f"CLOSURE VIOLATION n={n} arcs={arcs} sizes meet={cm} join={cj}")
                # resolution type
                shared=C1&C2
                cmset=frozenset(i for i,(u,v) in enumerate(D.arcs) if u in meet and v not in meet)
                cjset=frozenset(i for i,(u,v) in enumerate(D.arcs) if u in join and v not in join)
                if {cmset,cjset}=={C1,C2}:
                    types['comparable']+=1
                elif len(shared)>=2:
                    types['share>=2_comparable' if {cmset,cjset}=={C1,C2} else 'share>=2_other']+=1
                else:
                    # shared exactly 1 arc e; new cuts?
                    if cmset in (C1,C2) or cjset in (C1,C2):
                        types['partial']+=1
                    else:
                        types['mixing_or_chord']+=1
    print(f"\nn<= {nmax}: tight-cut pairs sharing >=1 arc checked: {checked_pairs}")
    print(f"  CROSS lemma violations (meet empty or join=V): {viol_cross}")
    print(f"  closure violations (meet/join cut size != 3):  {closure_viol}")
    print(f"  resolution types: {dict(types)}")

if __name__=='__main__':
    run(int(sys.argv[1]) if len(sys.argv)>1 else 6)
