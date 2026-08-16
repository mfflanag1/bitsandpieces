"""Instrument the FORCED chord: for odd m, the cyclic size-3 cut structure is
realizable at tau=3 only WITH a chord (for N>=m+2).  Which chord?  We sample
several structure-only (no-inducedness) models and tabulate the non-adjacent
hole pairs that appear as chords, plus the third-arc sharing pattern."""
import sys
from collections import Counter
from oddhole_exact import OddHoleEncoder
from verifier import sources, dicut_arcs, all_dicuts
from tau3_theory import minimal_dicuts, conflict_graph_size3


def chord_report(m, N, samples=8):
    chord_types = Counter()
    print(f"\n=== C_{m} N={N}: chorded structure-only models ===", flush=True)
    enc = OddHoleEncoder(m, N)
    enc.build_eager_tau()
    from pysat.solvers import Glucose3
    solver = Glucose3()
    for c in enc.clauses:
        solver.add_clause(c)
    found = 0
    while found < samples and solver.solve():
        model = solver.get_model()
        D, mset, hole_idx, hole_uw = enc.model_to_dag(model)
        pos = {a: i for i, a in enumerate(hole_idx)}
        # find chords among hole arcs (size-3 dicuts w/ two non-adjacent holes)
        chords = set()
        third_share = Counter()
        for S in sources(D):
            cut = dicut_arcs(D, S)
            if len(cut) != 3:
                continue
            hs = sorted(pos[a] for a in cut if a in pos)
            if len(hs) == 2:
                i, k = hs
                d = min((i - k) % m, (k - i) % m)
                if d != 1:
                    chords.add((i, k, d))
            # count how many designated-cut third arcs are shared
        for (i, k, d) in chords:
            chord_types[d] += 1
        if found == 0:
            print(f"  sample arcs={sorted(D.arcs)}")
            print(f"  hole arcs e_i={hole_uw}")
            print(f"  chords (i,k,dist): {sorted(chords)}")
        # block this exact arc-set to get a different model
        block = []
        for u in range(N):
            for w in range(u + 1, N):
                v = enc.arc(u, w)
                block.append(-v if v in mset else v)
        solver.add_clause(block)
        found += 1
    solver.delete()
    print(f"  chord-distance histogram over {found} models: {dict(chord_types)}",
          flush=True)
    return chord_types


if __name__ == "__main__":
    for (m, N) in [(5, 7), (5, 8), (7, 9), (7, 10), (9, 11)]:
        chord_report(m, N, samples=12)
