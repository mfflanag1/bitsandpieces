"""2026-11-17 STRICT variant (coordinator, after Codex review): label index/range checks,
verified requires extra==0, blocks matched to the canonical orbit list. Original: verify_certs.py.
2026-11-14d. Independent exact verifier (imports nothing from common.py / farkas.py / run_orbit.py).
For a certificate file certs/orbitOO_iI.json.gz it checks, in Fractions only:
 (1) the balanced-weight polytope on the 30 proper coalitions of 5 players has exactly the vertices
     it enumerates itself (supports of size <= 5 with linearly independent indicator columns and a
     strictly positive solution);
 (2) coverage: for both j, every vertex lam and every undominated choice vector (domination re-derived
     here from (P1),(P2) and the grand-worth order) that uses >= 2 games has a certificate;
 (3) each certificate y: rows rebuilt from their labels; y >= 0 on inequality rows; sum y_r row_r
     equals the excess functional exactly.
Soundness of (2): replacing a dominated choice by its dominator does not decrease the excess on any
family, and a single-game case has excess sum lam_S v^a(S) - G_a <= 0 (v^a exact, so balanced).
Usage: verify_certs.py certfile [more ...]"""
import sys, json, gzip, itertools
import os
REPO = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'inputs')  # copy of the source repository's results/ file
REPS = [o['representative'] for o in json.load(open(REPO + '/n5_k23_all_sharp_common_core_classification_exact.json'))['orbits']]
from fractions import Fraction as Fr

FULL = 31
PROPER = list(range(1, 31))


def solve_exact(cols):
    """Unique solution of sum_c lam_c 1_c = 1_N if columns independent, else None."""
    m = [[Fr(c >> p & 1) for c in cols] + [Fr(1)] for p in range(5)]
    k = len(cols); r = 0; piv = []
    for col in range(k):
        pr = next((i for i in range(r, 5) if m[i][col] != 0), None)
        if pr is None: return None  # dependent
        m[r], m[pr] = m[pr], m[r]
        inv = 1 / m[r][col]; m[r] = [x * inv for x in m[r]]
        for i in range(5):
            if i != r and m[i][col] != 0:
                f = m[i][col]; m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        piv.append(col); r += 1
    if any(m[i][k] != 0 for i in range(r, 5)): return None  # inconsistent
    return [m[i][k] for i in range(k)]


def balanced_vertices():
    out = []
    for size in range(1, 6):
        for cols in itertools.combinations(PROPER, size):
            un = 0
            for c in cols: un |= c
            if un != FULL: continue
            sol = solve_exact(cols)
            if sol is not None and all(x > 0 for x in sol):
                out.append(dict(zip(cols, sol)))
    return out


def le_closure(BL, S):
    le = {(a, b): a == b for a in range(5) for b in range(5)}
    for jj in range(2):
        for kk in range(3):
            le[(jj, 2 + kk)] = True
            if S & BL[jj][kk] != BL[jj][kk]: le[(2 + kk, jj)] = True
    for m in range(5):
        for a in range(5):
            for b in range(5):
                if le[(a, m)] and le[(m, b)]: le[(a, b)] = True
    return le


def G_ge(a, b, j):
    if a == b: return True
    if a >= 2 and b < 2: return True
    return a == 1 - j and b == j


def undominated(BL, S, istar, j):
    le = le_closure(BL, S); inS = (S >> istar) & 1
    d = lambda a, b: le[(a, b)] and (not inS or G_ge(a, b, j))
    return [a for a in range(5) if not any(b != a and d(a, b) and (not d(b, a) or b < a) for b in range(5))]


def row_of(label, BL):
    """Rebuild a cone row: returns (kind, {('v',a,S) or ('x',a,S,p): coeff})."""
    t = label[0]
    def chk(cond):
        if not cond: raise ValueError(('bad label', label))
    if t in ('E1', 'E2', 'W'):
        chk(type(label[1]) is int and 0 <= label[1] <= 4 and type(label[2]) is int and 1 <= label[2] <= 30)
    if t == 'E1':
        _, a, S = label; d = {('x', a, S, p): 1 for p in range(5)}; d[('v', a, FULL)] = -1; return 'eq', d
    if t == 'E2':
        _, a, S = label; d = {('x', a, S, p): 1 for p in range(5) if S >> p & 1}; d[('v', a, S)] = -1; return 'eq', d
    if t == 'W':
        _, a, S, U = label; assert U != S and 1 <= U <= 30 and 1 <= S <= 30
        d = {('x', a, S, p): -1 for p in range(5) if U >> p & 1}; d[('v', a, U)] = 1; return 'le', d
    if t in ('P1', 'P2'):
        _, s, k, U = label
        chk(s in (0, 1) and k in (0, 1, 2) and type(U) is int and 1 <= U <= 31)
        B = BL[s][k]
        if t == 'P1':
            assert U & B == B; return 'le', {('v', s, U): 1, ('v', 2 + k, U): -1}
        assert U & B != B; return 'eq', {('v', 2 + k, U): 1, ('v', s, U): -1}
    if t == 'G':
        _, j = label; chk(j in (0, 1)); return 'le', {('v', j, FULL): 1, ('v', 1 - j, FULL): -1}
    raise ValueError(label)


def excess(case, istar, j):
    c = {}
    def add(k, x): c[k] = c.get(k, 0) + x
    for S, l, a in case:
        add(('v', a, S), l)
        if S >> istar & 1: add(('v', a, FULL), -l); add(('v', j, FULL), l)
    add(('v', j, FULL), -1)
    return {k: x for k, x in c.items() if x != 0}


def verify(path, BV):
    D = json.load(gzip.open(path, 'rt')); BL = D['blocks']; istar = D['istar']
    rep = REPS[D['orbit']]; assert BL == [rep[:3], rep[3:]], ('blocks do not match canonical orbit', path)
    assert istar in range(5)
    have = {}
    for rec in D['certificates']:
        case = tuple((S, Fr(l), a) for S, l, a in rec['case'])
        have[(rec['j'], case)] = rec
    need = set()
    for j in range(2):
        for lam in BV:
            Ss = sorted(lam)
            for ch in itertools.product(*[undominated(BL, S, istar, j) for S in Ss]):
                if len(set(ch)) > 1: need.add((j, tuple((S, lam[S], a) for S, a in zip(Ss, ch))))
    missing = need - set(have)
    bad = 0
    for (j, case), rec in have.items():
        tot = {}
        ok = True
        for lab, val in rec['y']:
            lab = tuple(lab); y = Fr(val)
            try: kind, d = row_of(lab, BL)
            except (ValueError, AssertionError, IndexError, TypeError): ok = False; continue
            if lab[0] == 'G' and lab[1] != j: ok = False
            if kind == 'le' and y < 0: ok = False
            for k, x in d.items(): tot[k] = tot.get(k, 0) + y * x
        tot = {k: x for k, x in tot.items() if x != 0}
        if tot != excess(case, istar, j): ok = False
        bad += not ok
    return dict(file=path, orbit=D['orbit'], blocks=BL, istar=istar, certificates=len(have),
                required=len(need), missing=len(missing), extra=len(set(have) - need), invalid=bad,
                verified=(not missing and bad == 0 and not (set(have) - need)))


if __name__ == '__main__':
    BV = balanced_vertices()
    print(json.dumps(dict(balanced_vertices=len(BV))), flush=True)
    res = [verify(p, BV) for p in sys.argv[1:]]
    for r in res: print(json.dumps(r), flush=True)
