"""
Verify the H1 proof ingredients over all tau=3 DAGs n<=NMAX, for every triangle
{a,b,c} and every realizer triple A(>=a,b), B(>=a,c), K(>=b,c):

 (1) w is linear on down-sets: w(X) = sum_{v in X} beta_v, beta_v=outdeg-indeg.
 (2) pairwise meets tight: w(A&B)=w(B&K)=w(A&K)=3.
 (3) triple meet nontrivial: A&B&K nonempty  => w(A&B&K)=3.
 (4) identity: w(median) = w(A&B)+w(B&K)+w(A&K) - 2 w(A&B&K).
 (5) hence w(median)=3 and delta+(median)={a,b,c}.
Counts violations of each (should all be 0).
"""
import sys, itertools
from verifier import Digraph, min_dicut, all_dicuts, sources
from tau3_theory import cut_size_profile, conflict_graph_size3

def cutset(D,S):
    return frozenset(i for i,(u,v) in enumerate(D.arcs) if u in S and v not in S)
def w(D,S):
    return len(cutset(D,S))

def run(nmax):
    v_lin=v_pair=v_triple=v_ident=v_final=0; checked=0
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
            beta=[0]*n
            for (u,vv) in arcs: beta[u]+=1; beta[vv]-=1
            tights=[(cutset(D,set(S)),set(S)) for S in sources(D) if len(cutset(D,set(S)))==3]
            for a,b,c in itertools.combinations(list(V),3):
                if not (b in adj[a] and c in adj[a] and c in adj[b]): continue
                SAs=[S for (C,S) in tights if a in C and b in C]
                SBs=[S for (C,S) in tights if a in C and c in C]
                SKs=[S for (C,S) in tights if b in C and c in C]
                target=frozenset((a,b,c))
                for A in SAs:
                    for B in SBs:
                        for K in SKs:
                            checked+=1
                            # (1) linearity
                            if any(sum(beta[v] for v in Sx)!=w(D,Sx) for Sx in (A,B,K)):
                                v_lin+=1
                            AB=A&B; BK=B&K; AK=A&K; ABK=A&B&K
                            # (2)
                            if not (w(D,AB)==3 and w(D,BK)==3 and w(D,AK)==3):
                                v_pair+=1
                            # (3)
                            if len(ABK)==0 or w(D,ABK)!=3:
                                v_triple+=1
                            m=AB|BK|AK
                            # (4) identity
                            lhs=w(D,m); rhs=w(D,AB)+w(D,BK)+w(D,AK)-2*w(D,ABK)
                            if lhs!=rhs: v_ident+=1
                            # (5)
                            if not (0<len(m)<n and cutset(D,m)==target):
                                v_final+=1
    print(f"n<= {nmax}: realizer-triples checked={checked}")
    print(f"  (1) w-linearity violations:            {v_lin}")
    print(f"  (2) pairwise-meet-tight violations:    {v_pair}")
    print(f"  (3) triple-meet nonempty&tight viol.:  {v_triple}")
    print(f"  (4) median identity violations:        {v_ident}")
    print(f"  (5) delta+(median)=={{a,b,c}} viol.:     {v_final}")

if __name__=='__main__':
    run(int(sys.argv[1]) if len(sys.argv)>1 else 6)
