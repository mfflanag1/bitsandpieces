"""TASK 1, CHECK C: the CEGAR's system is STRICTLY STRONGER than the
profile-relaxation, constructively.

Machine-checks A and B show every learned clause is valid for genuine
realizations.  That makes CEGAR-UNSAT a sound PER-N exclusion.  The forall-N
chain, however, needs UNSAT of the profile-RELAXATION (Lemma suffbound), whose
constraint at a set X fires only when X is profile-defined:

    relaxation:  X profile-defined AND a down-set  =>  |delta^+(X)| >= 3
    learned:                       X a down-set    =>  |delta^+(X)| >= 3

This script exhibits an explicit assignment M' that

  (1) satisfies the base clauses,
  (2) is a legitimate profile-relaxation model -- EVERY profile-defined down-set
      has cut >= 3 and is chord-free,
  (3) yet violates the tau-schema at a concrete set X0,

so the learned clause at X0 excludes a legitimate relaxation model.  M' is built
exactly as Lemma lem:monotone prescribes: pad a genuine realizer with a
duplicate-profile vertex v' fed by one auxiliary arc.  X0 = V \\ {v'} is then a
down-set with a single leaving arc, and is NOT profile-defined (it contains v
but not its duplicate v'), so the relaxation never constrains it.

Finally we run the actual CEGAR at that N and report whether X0 is among the
sets it separates on -- i.e. whether a real run really does learn the clause
that kills M'.
"""
import pickle
import sys

sys.path.insert(0, '..')
from check_schema import realizer_profiles
from oddhole_exact import OddHoleEncoder
from verifier import Digraph, sources, dicut_arcs


def pad(m, N, arcs, hole_uw, prof, v):
    """Insert v' = v+1 duplicating pi(v), fed by the single arc v -> v'."""
    def sh(x):
        return x + 1 if x > v else x
    arcs2 = [(sh(u), sh(w)) for (u, w) in arcs] + [(v, v + 1)]
    arcs2.sort()
    prof2 = [None] * (N + 1)
    for u in range(N):
        prof2[sh(u)] = prof[u]
    prof2[v + 1] = prof[v]
    hole2 = [(sh(u), sh(w)) for (u, w) in hole_uw]
    return N + 1, arcs2, hole2, prof2


def profile_defined_sets(N, prof):
    """All X = {u : pi(u) in Bset} for Bset a set of realized profiles."""
    ps = sorted(set(prof), key=lambda s: sorted(s))
    out = {}
    for mask in range(1, (1 << len(ps)) - 1):
        B = {ps[i] for i in range(len(ps)) if (mask >> i) & 1}
        X = frozenset(u for u in range(N) if prof[u] in B)
        if 0 < len(X) < N:
            out[X] = B
    return out


def analyse(m, N, arcs, hole_uw, prof):
    D = Digraph(N, arcs)
    adj = lambda i, k: (i - k) % m in (1, m - 1)
    pd = profile_defined_sets(N, prof)
    worst = None
    chord = None
    for X in pd:
        leave = [(u, w) for (u, w) in arcs if u in X and w not in X]
        enter = [(u, w) for (u, w) in arcs if w in X and u not in X]
        if enter:
            continue                      # not a down-set: relaxation is silent
        if worst is None or len(leave) < worst:
            worst = len(leave)
        if len(leave) == 3:
            hs = [i for i in range(m)
                  if hole_uw[i][0] in X and hole_uw[i][1] not in X]
            for i in range(len(hs)):
                for k in range(i + 1, len(hs)):
                    if not adj(hs[i], hs[k]):
                        chord = (sorted(X), hs[i], hs[k])
    # all down-sets (profile-defined or not) with cut < 3
    small = []
    for S in sources(D):
        c = dicut_arcs(D, S)
        if len(c) < 3 and 0 < len(S) < N:
            small.append((sorted(S), len(c), frozenset(S) in pd))
    return {'min_profile_defined_cut': worst, 'profile_defined_chord': chord,
            'small_downsets': small}


def cegar_separated_sets(m, N, rounds=200):
    """Re-run the CEGAR, recording every X it separates on."""
    import itertools
    from pysat.solvers import Glucose3
    enc = OddHoleEncoder(m, N, symbreak=True)
    solver = Glucose3()
    for c in enc.clauses:
        solver.add_clause(c)
    seen_tau, seen_chord = set(), set()
    adj = lambda i, k: (i - k) % m in (1, m - 1)
    for _ in range(rounds):
        if not solver.solve():
            return seen_tau, seen_chord, 'UNSAT'
        model = solver.get_model()
        mset = set(l for l in model if l > 0)
        D, _, hole_idx, hole_uw = enc.model_to_dag(model)
        prof = {v: frozenset(j for j in range(m) if enc.p(v, j) in mset)
                for v in range(N)}
        hal = {hole_uw[i]: i for i in range(m) if hole_uw[i] is not None}
        ap = []
        nodes = sorted({prof[v] for v in range(N)}, key=lambda s: sorted(s))
        idx = {x: i for i, x in enumerate(nodes)}
        for (u, w) in D.arcs:
            if prof[u] - prof[w]:
                ap.append((idx[prof[u]], idx[prof[w]],
                           ('h', hal[(u, w)]) if (u, w) in hal else ('g',)))
        tv, cv_ = set(), set()
        for mask in range(1, (1 << len(nodes)) - 1):
            if any(((mask >> hi) & 1) and not ((mask >> ti) & 1)
                   for (ti, hi, _) in ap):
                continue
            lv = [lab for (ti, hi, lab) in ap
                  if ((mask >> ti) & 1) and not ((mask >> hi) & 1)]
            Bs = {nodes[i] for i in range(len(nodes)) if (mask >> i) & 1}
            X = frozenset(v for v in range(N) if prof[v] in Bs)
            if not (0 < len(X) < N):
                continue
            if len(lv) < 3:
                tv.add(X)
            if len(lv) == 3:
                hs = [l[1] for l in lv if l[0] == 'h']
                for a, b in itertools.combinations(hs, 2):
                    if not adj(a, b):
                        cv_.add((X, a, b))
        if not tv and not cv_:
            return seen_tau, seen_chord, 'SAT'
        for X in tv:
            seen_tau.add(X)
            for c in enc._tau_clauses(X):
                solver.add_clause(c)
        for (X, i, k) in cv_:
            seen_chord.add((X, i, k))
            for c in enc._induced_clauses(X, i, k):
                solver.add_clause(c)
    return seen_tau, seen_chord, 'ROUNDS'


if __name__ == '__main__':
    R = pickle.load(open('realizers.pkl', 'rb'))
    for key in [(6, 6), (8, 8)]:
        if key not in R:
            continue
        r = R[key]
        m, N, arcs, hole_uw = r['m'], r['N'], r['arcs'], r['hole_uw']
        pr = realizer_profiles(m, N, arcs, hole_uw)
        print(f"\n### C{m}: genuine realizer on N={N}; pad to N={N+1} "
              f"(Lemma lem:monotone)")
        sep_tau, sep_chord, st = cegar_separated_sets(m, N + 1)
        print(f"    CEGAR at N={N+1}: {st}; it separated on "
              f"{len(sep_tau)} tau-sets and {len(sep_chord)} chord-triples")
        for v in range(N):
            N2, arcs2, hole2, prof2 = pad(m, N, arcs, hole_uw, pr, v)
            info = analyse(m, N2, arcs2, hole2, prof2)
            X0 = frozenset(u for u in range(N2) if u != v + 1)
            leave0 = [(a, b) for (a, b) in arcs2 if a in X0 and b not in X0]
            enter0 = [(a, b) for (a, b) in arcs2 if b in X0 and a not in X0]
            legit = (info['min_profile_defined_cut'] is not None
                     and info['min_profile_defined_cut'] >= 3
                     and info['profile_defined_chord'] is None)
            killed = X0 in sep_tau
            print(f"  pad after v={v}: legitimate relaxation model={legit}; "
                  f"min profile-defined cut={info['min_profile_defined_cut']}; "
                  f"X0=V\\{{{v+1}}} down-set={not enter0} |leave(X0)|="
                  f"{len(leave0)}; X0 learned by the real run={killed}")
