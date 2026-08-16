"""
Finite N-independent reduction for C-bar-7.

Model (derived): a tau=3 DAG realizing the C-bar-7 profile structure assigns each
hole arc s in Z_7 a TAIL profile P_s subseteq Z_7 with W_s={s,s+1,s+2} subseteq P_s,
and HEAD profile Q_s = P_s \ W_s.  Build the profile digraph H:
   vertices R = { P_s : s } U { Q_s : s }   (distinct subsets of Z_7)
   arcs     A = { P_s -> Q_s : s }          (exactly 7 arcs)
For any down-set (in-neighbour-closed set) B of H, the vertex set X={v: pi(v) in B}
is a down-set of the real DAG D with |delta^+_D(X)| = |delta^+_H(B)| (auxiliary arcs
never cross).  Hence  min_dicut(D) <= min_dicut(H).  So if min_dicut(H) <= 2 for
EVERY choice of (P_s), then no tau=3 realization exists for any N.

min_dicut(H): minimize over nontrivial down-sets B of  #{s: P_s in B, Q_s notin B}.
A set B is a down-set of H iff for every s:  Q_s in B => P_s in B.
"""
import itertools
from itertools import combinations

FULL = frozenset(range(7))

def window(s):
    return frozenset({s % 7, (s+1) % 7, (s+2) % 7})

WIN = [window(s) for s in range(7)]

def config_H(Ps):
    """Ps: list of 7 frozensets, Ps[s] >= WIN[s].  Returns (nodes, arcs) with
    arcs as list of (Ps[s], Qs[s])."""
    arcs = []
    nodes = set()
    for s in range(7):
        P = Ps[s]
        Q = frozenset(P - WIN[s])
        arcs.append((P, Q))
        nodes.add(P); nodes.add(Q)
    return sorted(nodes, key=lambda x: (len(x), sorted(x))), arcs

def min_dicut_H(nodes, arcs):
    """Exact min over nontrivial down-sets B of #{s: P in B, Q notin B}.
    Down-set B: for each arc (P,Q): Q in B => P in B. Brute over subsets of nodes.
    Returns (mincut, witness_B)."""
    node_list = list(nodes)
    n = len(node_list)
    idx = {x: i for i, x in enumerate(node_list)}
    # arcs as index pairs
    ap = [(idx[P], idx[Q]) for (P, Q) in arcs]
    best = None; bestB = None
    for mask in range(1, (1 << n) - 1):   # nontrivial subsets
        ok = True
        for (pi, qi) in ap:
            if (mask >> qi) & 1 and not ((mask >> pi) & 1):
                ok = False; break
        if not ok:
            continue
        cut = 0
        for (pi, qi) in ap:
            if ((mask >> pi) & 1) and not ((mask >> qi) & 1):
                cut += 1
        if best is None or cut < best:
            best = cut; bestB = mask
            if best == 0:
                break
    B = frozenset(node_list[i] for i in range(n) if (bestB >> i) & 1)
    return best, B

def free_coords(s):
    return [j for j in range(7) if j not in WIN[s]]

def all_Ps_for(s):
    fc = free_coords(s)
    out = []
    for r in range(len(fc)+1):
        for extra in combinations(fc, r):
            out.append(frozenset(WIN[s]) | frozenset(extra))
    return out  # 16 options

if __name__ == "__main__":
    import sys
    mode = sys.argv[1] if len(sys.argv) > 1 else "sample"
    if mode == "sample":
        import random
        random.seed(1)
        opts = [all_Ps_for(s) for s in range(7)]
        worst = -1; worstcfg = None; worstB = None
        hard = 0
        N = int(sys.argv[2]) if len(sys.argv) > 2 else 200000
        dist = {}
        for it in range(N):
            Ps = [random.choice(opts[s]) for s in range(7)]
            nodes, arcs = config_H(Ps)
            mc, B = min_dicut_H(nodes, arcs)
            dist[mc] = dist.get(mc, 0) + 1
            if mc > worst:
                worst = mc; worstcfg = Ps; worstB = B
        print("distribution of min_dicut(H) over", N, "random configs:", dist)
        print("WORST (max) min_dicut(H) =", worst)
        print("worst config Ps:", [sorted(P) for P in worstcfg])
        print("witness down-set:", [sorted(b) for b in worstB])
