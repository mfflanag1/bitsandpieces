"""
Independent validator: given a SAT model of the profile-relaxation (from
pm_decider.RelaxEncoder), reconstruct H_m directly from the profiles and check,
by brute force over ALL down-sets of H_m, that it is a genuine profile-relaxation
model: (A) min-dicut(H_m) >= 3 and (B) no down-set of H_m has cut exactly 3
carrying two non-adjacent hole-arcs.

This does NOT trust the SAT encoding; it recomputes (A),(B) from scratch on the
finite object H_m, so it catches any encoding bug that would make a spurious SAT.
For UNSAT there is nothing to validate here (soundness is the guard argument in
pm_decider); UNSAT is cross-checked separately by re-running under a 2nd solver.
"""
from itertools import combinations


def reconstruct_Hm(enc, model, m, N):
    mset = set(l for l in model if l > 0)
    prof = {v: frozenset(j for j in range(m) if enc.p(v, j) in mset) for v in range(N)}
    # arcs of the realized digraph
    arcs = [(u, w) for u in range(N) for w in range(u + 1, N)
            if enc.arc(u, w) in mset]
    # hole labels by the he-selector (NOT by cross-vector shape -- avoids the old bug)
    hole_label = {}
    for i in range(m):
        for (u, w) in arcs:
            if enc.he(u, w, i) in mset:
                hole_label[(u, w)] = i
                break
    # profile-changing arcs -> H_m
    Harcs = []
    for (u, w) in arcs:
        cv = prof[u] - prof[w]
        if not cv:
            continue  # auxiliary
        lab = ('h', hole_label[(u, w)]) if (u, w) in hole_label else ('g',)
        Harcs.append((prof[u], prof[w], lab))
    nodes = sorted(set([a[0] for a in Harcs] + [a[1] for a in Harcs]),
                   key=lambda x: (len(x), sorted(x)))
    return prof, Harcs, nodes


def check_AB(m, nodes, Harcs):
    """Brute over every nontrivial down-set of H_m. Returns (min_dicut, chord_found,
    n_downsets)."""
    idx = {x: i for i, x in enumerate(nodes)}
    n = len(nodes)
    ap = [(idx[t], idx[h], lab) for (t, h, lab) in Harcs]

    def adjacent(i, k):
        d = (i - k) % m
        return d == 1 or d == m - 1

    best = 99
    chord = None
    ndown = 0
    for mask in range(1, (1 << n) - 1):
        ok = True
        for (ti, hi, lab) in ap:
            if (mask >> hi) & 1 and not ((mask >> ti) & 1):
                ok = False
                break
        if not ok:
            continue
        ndown += 1
        leaving = [lab for (ti, hi, lab) in ap
                   if ((mask >> ti) & 1) and not ((mask >> hi) & 1)]
        cut = len(leaving)
        if cut < best:
            best = cut
        if cut == 3:
            hs = [lab[1] for lab in leaving if lab[0] == 'h']
            for a, b in combinations(hs, 2):
                if not adjacent(a, b):
                    chord = (mask, hs)
    return best, chord, ndown


def validate(enc, model, m, N):
    prof, Harcs, nodes = reconstruct_Hm(enc, model, m, N)
    nh = sum(1 for _, _, lab in Harcs if lab[0] == 'h')
    ng = sum(1 for _, _, lab in Harcs if lab[0] == 'g')
    mindicut, chord, ndown = check_AB(m, nodes, Harcs)
    ok = (mindicut >= 3) and (chord is None) and (nh == m)
    print(f"    validate C_{m}: |H_m nodes|={len(nodes)} hole-arcs={nh} g-arcs={ng} "
          f"down-sets={ndown} min-dicut(H_m)={mindicut} chord={chord is not None}")
    print(f"    (A) min-dicut>=3: {mindicut>=3}   (B) no profile-chord: {chord is None}"
          f"   => genuine relaxation model: {ok}")
    return ok


if __name__ == "__main__":
    import sys
    from pm_decider import decide_Pm
    m = int(sys.argv[1])
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 2 * m + 1
    st, Nn, payload = decide_Pm(m, N=N, induced=True, verbose=True)
    if st == 'SAT':
        enc, model, D, mset, hole_idx, hole_uw = payload
        validate(enc, model, m, Nn)
    else:
        print(f"    UNSAT -> nothing to validate (soundness = guard argument).")
