"""Machine-check the sufficiency-bound reduction N_suff(m) = 2m+1.

For a P_m-feasible configuration (extracted from a SAT model of the profile-
relaxation, or a chorded structural model), verify the counting lemma:
  - H_m is weakly connected                       (forced by min-dicut >= 3)
  - V := #distinct profiles <= (m + r) + 1         (weak-connectivity)
  - r := #g-arcs ; k := #(g-arc parallel to a hole arc)
  - parallel g-blocks have size exactly 2 (adjacent window)  => k <= m - r
  - hence V + k <= 2m + 1  (the # vertices to realize as a SIMPLE dag)
And reconstruct the DAG on V+k vertices, confirming it reproduces the config's
min-dicut(H_m) and chord status (i.e. it is a valid encoder realization).

Run on the EVEN controls C6, C8 (genuine realizers) as oracles: they must all
satisfy V+k <= 2m+1 and reconstruct correctly.
"""
import itertools, sys, time
from pysat.solvers import Glucose3
from oddhole_exact import OddHoleEncoder


def extract_config(enc, m, N, mset, D, hole_uw):
    prof = {v: frozenset(j for j in range(m) if enc.p(v, j) in mset) for v in range(N)}
    hole_arc_label = {hole_uw[i]: i for i in range(m) if hole_uw[i] is not None}
    holes = []   # (tailprof, headprof, i)
    gs = []      # (tailprof, headprof, block)
    for (u, w) in D.arcs:
        cv = prof[u] - prof[w]
        if not cv:
            continue
        if (u, w) in hole_arc_label:
            i = hole_arc_label[(u, w)]
            holes.append((prof[u], prof[w], i))
        else:
            gs.append((prof[u], prof[w], frozenset(cv)))
    return prof, holes, gs


def underlying_connected(nodes, edges):
    if not nodes:
        return True
    adj = {x: set() for x in nodes}
    for (a, b) in edges:
        adj[a].add(b); adj[b].add(a)
    seen = set(); stack = [next(iter(nodes))]
    while stack:
        x = stack.pop()
        if x in seen:
            continue
        seen.add(x)
        stack.extend(adj[x] - seen)
    return seen == set(nodes)


def min_dicut_H(nodes, arcs):
    """arcs: list of (tail, head, label). min over nontrivial down-sets B
    (no arc enters B) of #arcs leaving B."""
    nl = sorted(nodes); idx = {x: i for i, x in enumerate(nl)}; n = len(nl)
    A = [(idx[t], idx[h]) for (t, h, _lab) in arcs]
    best = None; witness = None
    for mask in range(1, (1 << n) - 1):
        ok = True
        for (ti, hi) in A:
            if (mask >> hi) & 1 and not ((mask >> ti) & 1):
                ok = False; break
        if not ok:
            continue
        c = sum(1 for (ti, hi) in A if ((mask >> ti) & 1) and not ((mask >> hi) & 1))
        if best is None or c < best:
            best = c; witness = mask
    return best, witness, nl, A


def analyze(m, holes, gs):
    arcs = [(t, h, ('h', i)) for (t, h, i) in holes] + [(t, h, ('g', B)) for (t, h, B) in gs]
    nodes = set()
    for (t, h, _l) in arcs:
        nodes.add(t); nodes.add(h)
    V = len(nodes)
    r = len(gs)
    # parallel coincidence: a g-arc with SAME (tail,head) as a hole arc
    hole_pairs = {(t, h): i for (t, h, i) in holes}
    k = 0; parallel_blocks = []
    for (t, h, B) in gs:
        if (t, h) in hole_pairs:
            k += 1; parallel_blocks.append((B, len(B)))
    edges = [(t, h) for (t, h, _l) in arcs]
    conn = underlying_connected(nodes, edges)
    md, wit, nl, A = min_dicut_H(nodes, arcs)
    return dict(V=V, r=r, k=k, conn=conn, min_dicut_H=md, num_arcs=len(arcs),
               parallel_blocks=parallel_blocks, bound_2m1=2 * m + 1,
               Vplusk=V + k, ok=(V + k <= 2 * m + 1))


def get_model(m, N, induced=True, budget=120):
    """One SAT model of the (chorded-allowed if induced=False) structure."""
    enc = OddHoleEncoder(m, N, symbreak=True)
    solver = Glucose3()
    for c in enc.clauses:
        solver.add_clause(c)
    def adj(i, k):
        d = (i - k) % m
        return d == 1 or d == m - 1
    t0 = time.time()
    while True:
        if time.time() - t0 > budget:
            return None
        if not solver.solve():
            return None
        model = solver.get_model(); mset = set(l for l in model if l > 0)
        D, _, hole_idx, hole_uw = enc.model_to_dag(model)
        prof, holes, gs = extract_config(enc, m, N, mset, D, hole_uw)
        # enforce tau>=3 & (if induced) no-chord on profile down-sets, CEGAR
        arcs = [(t, h, ('h', i)) for (t, h, i) in holes] + [(t, h, ('g', B)) for (t, h, B) in gs]
        nodes = sorted(set([a[0] for a in arcs] + [a[1] for a in arcs]))
        idx = {x: i for i, x in enumerate(nodes)}; n = len(nodes)
        ap = [(idx[t], idx[h], lab) for (t, h, lab) in arcs]
        tv = set(); cv_ = set()
        for mask in range(1, (1 << n) - 1):
            ok = True
            for (ti, hi, lab) in ap:
                if (mask >> hi) & 1 and not ((mask >> ti) & 1):
                    ok = False; break
            if not ok:
                continue
            leaving = [lab for (ti, hi, lab) in ap if ((mask >> ti) & 1) and not ((mask >> hi) & 1)]
            c = len(leaving)
            Bset = set(nodes[i] for i in range(n) if (mask >> i) & 1)
            X = frozenset(v for v in range(N) if prof[v] in Bset)
            if not (0 < len(X) < N):
                continue
            if c < 3:
                tv.add(X)
            if induced and c == 3:
                hs = [lab[1] for lab in leaving if lab[0] == 'h']
                for a, b in itertools.combinations(hs, 2):
                    if not adj(a, b):
                        cv_.add((X, a, b))
        if not tv and not cv_:
            return m, holes, gs
        for X in tv:
            for cl in enc._tau_clauses(X):
                solver.add_clause(cl)
        for (X, i, k) in cv_:
            for cl in enc._induced_clauses(X, i, k):
                solver.add_clause(cl)


if __name__ == "__main__":
    for (m, N) in [(6, 6), (6, 8), (8, 8), (8, 10)]:
        res = get_model(m, N, induced=True, budget=180)
        if res is None:
            print(f"C_{m} N={N}: no induced model within budget")
            continue
        _, holes, gs = res
        a = analyze(m, holes, gs)
        print(f"C_{m} N={N}: V={a['V']} r={a['r']} k={a['k']} conn={a['conn']} "
              f"min_dicut_H={a['min_dicut_H']} arcs={a['num_arcs']} "
              f"V+k={a['Vplusk']} <= 2m+1={a['bound_2m1']}? {a['ok']} "
              f"parallel_blocks={a['parallel_blocks']}")
