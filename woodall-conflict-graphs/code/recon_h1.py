"""
Find the construction behind H1: given a triangle {a,b,c} with pairwise tight
cuts A=delta+(SA) (a,b), B=delta+(SB) (a,c), K=delta+(SK) (b,c), which lattice
combination of SA,SB,SK is a down-set with cut EXACTLY {a,b,c}?
Test candidates: meets/joins/mixed. Report which always works.
"""
import sys, itertools
from collections import Counter
from verifier import Digraph, min_dicut, all_dicuts, sources, dicut_arcs
from tau3_theory import cut_size_profile, conflict_graph_size3

def cutset(D, S):
    return frozenset(i for i,(u,v) in enumerate(D.arcs) if u in S and v not in S)

def run(nmax):
    pattern=Counter(); tri_total=0; found_fail=0
    for n in range(4,nmax+1):
        slots=[(i,j) for i in range(n) for j in range(i+1,n)]
        for mask in range(1<<len(slots)):
            arcs=[slots[k] for k in range(len(slots)) if (mask>>k)&1]
            if len(arcs)<3: continue
            D=Digraph(n,arcs)
            tau,_=min_dicut(D)
            if tau==float('inf') or tau!=3: continue
            dc=all_dicuts(D); prof,mins=cut_size_profile(D,dc)
            V,adj,tri=conflict_graph_size3(mins)
            if len(V)<3: continue
            allsrc=[set(S) for S in sources(D)]
            # map arc-pair -> list of down-sets whose tight cut contains both
            tights=[(cutset(D,S),S) for S in allsrc if len(cutset(D,S))==3]
            for a,b,c in itertools.combinations(list(V),3):
                if not (b in adj[a] and c in adj[a] and c in adj[b]): continue
                tri_total+=1
                # realizers -- FORCE the hard case: third arc != triangle's 3rd vertex
                SAs=[S for (C,S) in tights if a in C and b in C and c not in C]
                SBs=[S for (C,S) in tights if a in C and c in C and b not in C]
                SKs=[S for (C,S) in tights if b in C and c in C and a not in C]
                if not (SAs and SBs and SKs):
                    continue   # some pair only witnessed by {a,b,c} itself; skip
                target=frozenset((a,b,c))
                # does SOME combination give cut == target?
                labels=[]
                # try all triples of realizers and standard combos
                combos_ok=set()
                for SA in SAs:
                    for SB in SBs:
                        for SK in SKs:
                            cand={
                                'SA&SB':SA&SB,'SA|SB':SA|SB,
                                'SA&SK':SA&SK,'SA|SK':SA|SK,
                                'SB&SK':SB&SK,'SB|SK':SB|SK,
                                'SA&SB&SK':SA&SB&SK,'SA|SB|SK':SA|SB|SK,
                                '(SA&SB)|SK':(SA&SB)|SK,'(SA|SB)&SK':(SA|SB)&SK,
                            }
                            for name,T in cand.items():
                                if 0<len(T)<n and cutset(D,T)==target:
                                    combos_ok.add(name)
                if combos_ok:
                    # record the simplest single label that works this instance
                    pattern[frozenset(combos_ok)]+=1
                else:
                    found_fail+=1
    print(f"n<= {nmax}: triangles {tri_total}, no-combo-found {found_fail}")
    print("which combinations realize {a,b,c} (as sets of working labels):")
    # summarize: for each label, in how many triangles did it work
    per_label=Counter()
    for s,cnt in pattern.items():
        for lab in s: per_label[lab]+=cnt
    for lab,cnt in per_label.most_common():
        print(f"   {lab:14} works in {cnt}/{tri_total}")

if __name__=='__main__':
    run(int(sys.argv[1]) if len(sys.argv)>1 else 5)
