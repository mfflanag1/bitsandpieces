"""
Build the census of tau=3 size-3 min-cut conflict graphs over all simple DAGs
on n vertices (topological labelling), dedup to unique graphs up to iso, and
classify each into perfect subclasses.

Usage: python3 census_classify.py NMIN NMAX  [minverts]
"""

import sys
import itertools
from collections import defaultdict, Counter
import networkx as nx

from verifier import Digraph, min_dicut, all_dicuts
from tau3_theory import cut_size_profile, conflict_graph_size3
from graphclass import classify, to_nx


def conflict_nx(D):
    tau, _ = min_dicut(D)
    if tau == float('inf') or tau != 3:
        return None
    dc = all_dicuts(D)
    prof, mins = cut_size_profile(D, dc)
    V, adj, tri = conflict_graph_size3(mins)
    if not V:
        return None
    G = to_nx(V, adj)
    return G, dict(prof)


def census(nmin, nmax, minverts=4):
    # unique graphs keyed by (n,m,wl-hash) buckets -> list of representatives
    buckets = defaultdict(list)
    uniq = []            # list of representative nx graphs
    counts = []          # multiplicity of each representative
    all_size3_flag = []  # whether it came from an all-size-3 DAG (at least once)
    total_dags = 0
    for n in range(nmin, nmax + 1):
        slots = [(i, j) for i in range(n) for j in range(i + 1, n)]
        S = len(slots)
        for mask in range(1 << S):
            arcs = [slots[k] for k in range(S) if (mask >> k) & 1]
            if len(arcs) < 3:
                continue
            D = Digraph(n, arcs)
            res = conflict_nx(D)
            if res is None:
                continue
            G, prof = res
            total_dags += 1
            if G.number_of_nodes() < minverts:
                continue
            allsize3 = set(prof.keys()) == {3}
            key = (G.number_of_nodes(), G.number_of_edges(),
                   nx.weisfeiler_lehman_graph_hash(G))
            found = None
            for idx in buckets[key]:
                if nx.is_isomorphic(uniq[idx], G):
                    found = idx
                    break
            if found is None:
                buckets[key].append(len(uniq))
                uniq.append(G)
                counts.append(1)
                all_size3_flag.append(allsize3)
            else:
                counts[found] += 1
                all_size3_flag[found] = all_size3_flag[found] or allsize3
    return uniq, counts, all_size3_flag, total_dags


def main():
    nmin = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    nmax = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    minverts = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    uniq, counts, a3, total = census(nmin, nmax, minverts)
    print(f"=== census n={nmin}..{nmax}, conflict graphs with >= {minverts} verts ===")
    print(f"DAGs with tau=3 and a nonempty conflict graph: {total}")
    print(f"unique conflict graphs (up to iso): {len(uniq)}")

    tally = Counter()
    class_keys = ["chordal", "comparability", "cocomparability", "interval",
                  "weakly_chordal", "has_C4", "perfect"]
    per_class = {k: 0 for k in class_keys}
    per_class_w = {k: 0 for k in class_keys}   # weighted by multiplicity
    not_perfect = []
    not_wchordal = []
    not_comp_not_cocomp = []
    imperfect_examples = []
    maxn = 0
    for G, mult in zip(uniq, counts):
        c = classify(G)
        maxn = max(maxn, c["n"])
        for k in class_keys:
            if c[k]:
                per_class[k] += 1
                per_class_w[k] += mult
        if not c["perfect"]:
            not_perfect.append((G, mult))
        if not c["weakly_chordal"]:
            not_wchordal.append((G, mult))
        if not c["comparability"] and not c["cocomparability"]:
            not_comp_not_cocomp.append((G, mult, c))

    print(f"max conflict-graph vertices: {maxn}")
    print(f"\n{'class':18} {'#unique':>8} {'#weighted':>12}")
    for k in class_keys:
        print(f"{k:18} {per_class[k]:>8} {per_class_w[k]:>12}")
    print(f"{'TOTAL':18} {len(uniq):>8} {sum(counts):>12}")

    print(f"\nNOT perfect: {len(not_perfect)} unique")
    print(f"NOT weakly-chordal: {len(not_wchordal)} unique")
    print(f"neither comparability NOR co-comparability: {len(not_comp_not_cocomp)} unique")
    for G, mult, c in not_comp_not_cocomp[:10]:
        print(f"   n={c['n']} m={c['m']} chordal={c['chordal']} interval={c['interval']} "
              f"wchordal={c['weakly_chordal']} C4={c['has_C4']} mult={mult} "
              f"edges={sorted(tuple(sorted(e)) for e in G.edges())}")


if __name__ == "__main__":
    main()
