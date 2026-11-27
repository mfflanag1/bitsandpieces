#!/usr/bin/env python3
"""Fano-institution LP certificates for the coalition skeleton (s-destruction-proofness).

Two subcommands:

  solve CLS S OUT.json      rebuild the finite-profile LP of
                            checks/fano/gate_scripts/fano_lp.py (class CLS, coalition size S,
                            DP contract), solve it (SciPy/HiGHS), rationalise the dual, check it in
                            exact arithmetic, and write the support rows WITH their concrete
                            realisation (profile, coalition, lowered profile, packing/cover
                            witnesses, and a GL(3,2) x S_5 witness for every payment term).
  lean CERT.json NAME OUT.lean
                            emit a Lean file (standard library only) proving
                            `NAME : FanoK3.Admissible y κ → BoolDP S y → bound ≤ κ`.

The LP construction (profile class, orbit variables, rows) is copied from fano_lp.py; the
row metadata is the only addition.  Masks: bit t of a report is resource t (Lean `Fin 7`),
i.e. the nonzero vector t+1 of F_2^3.
"""
import itertools, json, sys
from fractions import Fraction as Fr

N_OWN = 5
ROWS = list(range(1, 8))
LINES = sorted({tuple(sorted((a, b, a ^ b))) for a in ROWS for b in ROWS if a != b})
assert len(LINES) == 7


def gl32():
    mats = []
    for cols in itertools.product(ROWS, repeat=3):
        img = {}
        for v in range(8):
            w = 0
            for k in range(3):
                if v >> k & 1:
                    w ^= cols[k]
            img[v] = w
        if len(set(img.values())) == 8:
            mats.append(tuple(img[v] for v in range(8)))
    return mats


G0 = gl32()
assert len(G0) == 168


def mask_img(g, m):
    out = 0
    for r in ROWS:
        if m >> (r - 1) & 1:
            out |= 1 << (g[r] - 1)
    return out


IMG = [[mask_img(g, m) for m in range(128)] for g in G0]


def cap_of(masks):
    return tuple(sum(1 for m in masks if m >> (r - 1) & 1) for r in ROWS)


_F = {}


def F(cap):
    """exact Fano packing value with rational packing x and cover w (x, w indexed by LINES / rows)."""
    if cap in _F:
        return _F[cap]
    import numpy as np
    from scipy.optimize import linprog
    if sum(1 for c in cap if c > 0) < 3:
        _F[cap] = (Fr(0), [Fr(0)] * 7, None)
        return _F[cap]
    A = np.zeros((7, 7))
    for j, L in enumerate(LINES):
        for r in L:
            A[r - 1, j] = 1
    res = linprog(-np.ones(7), A_ub=A, b_ub=np.array(cap, float), bounds=(0, None), method="highs")
    x = [Fr(v).limit_denominator(12) for v in res.x]
    w = [Fr(-v).limit_denominator(12) for v in res.ineqlin.marginals]
    assert all(v >= 0 for v in x) and all(v >= 0 for v in w)
    for r in range(7):
        assert sum(x[j] for j in range(7) if A[r, j]) <= cap[r]
    for L in LINES:
        assert sum(w[r - 1] for r in L) >= 1
    val = sum(x)
    assert val == sum(w[r] * cap[r] for r in range(7)), (cap, x, w)
    _F[cap] = (val, x, w)
    return _F[cap]


def canon_profile(p):
    return min(tuple(sorted(IMG[g][m] for m in p)) for g in range(len(G0)))


_pc = {}


def canon_pointed(p, i):
    """(key, index of g in G0) with key = (own image, sorted other images), minimal over GL(3,2)."""
    key0 = (p[i], tuple(sorted(p[:i] + p[i + 1:])))
    if key0 in _pc:
        return _pc[key0]
    best = None
    for gi in range(len(G0)):
        g = IMG[gi]
        k = (g[p[i]], tuple(sorted(g[p[j]] for j in range(len(p)) if j != i)))
        if best is None or k < best[0]:
            best = (k, gi)
    _pc[key0] = best
    return best


def build(cls, s):
    vals = [m for m in range(128) if bin(m).count("1") <= cls]
    reps = sorted({canon_profile(p) for p in itertools.combinations_with_replacement(vals, N_OWN)})
    var = {}

    def v(p, i):
        k = canon_pointed(p, i)[0]
        if k not in var:
            var[k] = len(var) + 1  # index 0 = kappa
        return var[k]

    rows = []  # (coeffs, rhs, meta)
    owners = range(N_OWN)
    for h in reps:
        Fh = F(cap_of(h))[0]
        d = {0: Fh}
        for i in owners:
            d[v(h, i)] = d.get(v(h, i), 0) - 1
        rows.append((d, Fr(0), ("budget", h, None, tuple(owners))))
        for r in range(1, N_OWN + 1):
            for C in itertools.combinations(owners, r):
                FC = F(cap_of([h[i] for i in C]))[0]
                if FC > 0:
                    d = {}
                    for i in C:
                        d[v(h, i)] = d.get(v(h, i), 0) + 1
                    rows.append((d, FC, ("cover", h, None, C)))
        active = [i for i in owners if h[i]]
        for r in range(1, min(s, len(active)) + 1):
            for D in itertools.combinations(active, r):
                choices = [[sm for sm in range(h[i]) if sm & h[i] == sm] for i in D]
                for low in itertools.product(*choices):
                    l = list(h)
                    for i, sm in zip(D, low):
                        l[i] = sm
                    l = tuple(l)
                    others = [j for j in owners if j not in D]
                    for extra in range(0, s - r + 1):
                        for E in itertools.combinations(others, extra):
                            C = D + E
                            d = {}
                            for i in C:
                                d[v(h, i)] = d.get(v(h, i), 0) + 1
                                d[v(l, i)] = d.get(v(l, i), 0) - 1
                            d = {k: c for k, c in d.items() if c != 0}
                            if d:
                                rows.append((d, Fr(0), ("dp", h, l, tuple(sorted(C)))))
    return reps, var, rows


def solve(cls, s, outpath):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix
    reps, var, rows = build(cls, s)
    nv = len(var) + 1
    A = lil_matrix((len(rows), nv))
    b = np.zeros(len(rows))
    for k, (d, rhs, _) in enumerate(rows):
        for j, c in d.items():
            A[k, j] = -float(c)
        b[k] = -float(rhs)
    c = np.zeros(nv)
    c[0] = 1
    res = linprog(c, A_ub=A.tocsr(), b_ub=b, bounds=(0, None), method="highs")
    assert res.status == 0, res.message
    lam = [max(Fr(0), Fr(-m).limit_denominator(10 ** 6)) for m in res.ineqlin.marginals]
    col = [Fr(0)] * nv
    for (d, rhs, _), l in zip(rows, lam):
        if l:
            for j, cc in d.items():
                col[j] += l * cc
    assert all(col[j] <= (1 if j == 0 else 0) for j in range(nv)), "dual infeasible after rounding"
    lower = sum(l * rhs for (d, rhs, _), l in zip(rows, lam))
    inv = {j: k for k, j in var.items()}
    out = []
    for (d, rhs, meta), l in zip(rows, lam):
        if not l:
            continue
        kind, h, lo, C = meta
        row = dict(kind=kind, weight=str(l), rhs=str(rhs), profile=list(h), coalition=list(C))
        if kind == "budget":
            val, x, w = F(cap_of(h))
            row["F"] = str(val)
            row["cover"] = [str(t) for t in w]
        elif kind == "cover":
            val, x, w = F(cap_of([h[i] for i in C]))
            row["packing"] = [str(t) for t in x]
        else:
            row["low"] = list(lo)
        terms = []
        prof_terms = [(h, i, 1) for i in C] + ([(lo, i, -1) for i in C] if kind == "dp" else [])
        for p, i, sgn in prof_terms:
            k, gi = canon_pointed(p, i)
            terms.append(dict(profile=list(p), owner=i, sign=sgn, key=[k[0], list(k[1])],
                              g=list(G0[gi])))
        row["terms"] = terms
        row["coeffs"] = {("kappa" if j == 0 else json.dumps([inv[j][0], list(inv[j][1])])): str(cc)
                         for j, cc in d.items()}
        out.append(row)
    json.dump(dict(cls=cls, s=s, contract="DP", lower=str(lower), rows=out,
                   profile_orbits=len(reps), variables=nv, lp_rows=len(rows)),
              open(outpath, "w"), indent=1)
    print("lower", lower, "support", len(out))


# ---------------------------------------------------------------------------------------------
# Lean emission (standard library only)


def vec(bits):
    return '![' + ', '.join('true' if b else 'false' for b in bits) + ']'


def rep(m):
    return vec([(m >> t) & 1 for t in range(7)])


def prof(p):
    return '![' + ', '.join(rep(m) for m in p) + ']'


def compose(f, g):
    return [f[g[x]] for x in range(len(g))]


def swap(n, a, b):
    s = list(range(n))
    s[a], s[b] = b, a
    return s


def perm_term(pi, n):
    cur = list(range(n))
    sw = []
    while cur != list(pi):
        a = next(x for x in range(n) if cur[x] != pi[x])
        b = next(x for x in range(n) if cur[x] == pi[a])
        cur = compose(cur, swap(n, a, b))
        sw.append((a, b))
    if not sw:
        return '(1 : Equiv.Perm (Fin %d))' % n
    return '(' + ' * '.join('Equiv.swap (%d : Fin %d) %d' % (a, n, b) for a, b in sw) + ')'


def img(g, m):
    return sum(1 << (g[r] - 1) for r in range(1, 8) if m >> (r - 1) & 1)


def fin_set(C):
    return '({' + ', '.join(str(i) for i in C) + '} : Finset (Fin 5))'


def lean(certpath, name, outpath):
    d = json.load(open(certpath))
    s = d['s']
    keys = []

    def kidx(k):
        k = (k[0], tuple(k[1]))
        if k not in keys:
            keys.append(k)
        return keys.index(k)

    for r in d['rows']:
        for t in r['terms']:
            kidx(t['key'])
    pdefs = {}

    def pname(p):
        p = tuple(p)
        if p not in pdefs:
            pdefs[p] = 'Q%d' % len(pdefs)
        return pdefs[p]

    out = []
    A = out.append
    A('/-')
    A('  Fano certificate: every class-%d-restricted %d-DP rule has kappa >= %s.' % (d['cls'], s, d['lower']))
    A('  GENERATED by gen/fano_cert.py from %s; do not edit by hand.'
      % certpath.split('/')[-1])
    A('  %d support rows (of %d LP rows), %d payment variables.' % (len(d['rows']), d['lp_rows'], len(keys)))
    A('-/')
    A('import CoalitionSize.Coalition.Defs')
    A('')
    A('namespace Coalition.%s' % name)
    A('')
    A('open FanoK3')
    A('')
    A('set_option linter.unusedVariables false')
    A('set_option linter.unusedSimpArgs false')
    A('')
    for n, k in enumerate(keys):
        A('def K%d : FanoK3.Profile := %s' % (n, prof((k[0],) + k[1])))
    body_rows = []
    for ri, r in enumerate(d['rows']):
        lines = []
        B = lines.append
        hP = pname(r['profile'])
        lP = pname(r['low']) if r['kind'] == 'dp' else None
        eqs = []
        ns = []
        for t in r['terms']:
            P = hP if t['sign'] > 0 else lP
            i = t['owner']
            k = (t['key'][0], tuple(t['key'][1]))
            n = keys.index(k)
            K = (k[0],) + k[1]
            p = t['profile']
            e = 'e%d' % len(eqs)
            if list(p) == list(K) and i == 0:
                B('  have %s : y %s %d = y K%d 0 := rfl' % (e, P, i, n))
            else:
                g = t['g']
                gp = [g[u + 1] - 1 for u in range(7)]
                imgs = [img(g, m) for m in p]
                assert imgs[i] == K[0]
                sigma = [None] * 5
                sigma[0] = i
                used = {i}
                for j in range(1, 5):
                    x = next(x for x in range(5) if x not in used and imgs[x] == K[j])
                    sigma[j] = x
                    used.add(x)
                gt, st = perm_term(gp, 7), perm_term(sigma, 5)
                B('  have %s : y %s %d = y K%d 0 := by' % (e, P, i, n))
                B('    have := h.equiv %s %s (by decide) %s %d' % (gt, st, P, i))
                B('    rw [show act %s %s %s = K%d by decide, show (%s).symm %d = 0 by decide] at this'
                  % (gt, st, P, n, st, i))
                B('    exact this.symm')
            eqs.append(e)
            ns.append((t['sign'], n))
        C = r['coalition']
        if r['kind'] == 'budget':
            w = [Fr(t) for t in r['cover']]
            k = 1
            for t in w:
                k = k * t.denominator // __import__('math').gcd(k, t.denominator)
            wv = [int(t * k) for t in w]
            Fv = Fr(r['F'])
            tot = Fv * k
            assert tot.denominator == 1
            wl = '![' + ', '.join(map(str, wv)) + ']'
            B('  have hb := h.budget %s %s %d (by norm_num) (by decide)' % (hP, wl, k))
            B('  rw [show (∑ r, (%s : Fin 7 → ℕ) r * cap %s (fun _ => true) r) = %d by decide] at hb'
              % (wl, hP, int(tot)))
            B('  simp only [Fin.sum_univ_five] at hb')
            B('  rw [%s] at hb' % ', '.join(eqs))
            B('  push_cast at hb')
            B('  linarith')
            stmt = ' + '.join('y K%d 0' % n for _, n in ns) + ' ≤ %s * κ' % Fv
        elif r['kind'] == 'cover':
            x = [Fr(t) for t in r['packing']]
            k = 1
            for t in x:
                k = k * t.denominator // __import__('math').gcd(k, t.denominator)
            xv = [int(t * k) for t in x]
            tot = sum(xv)
            rhs = Fr(r['rhs'])
            assert Fr(tot, k) == rhs
            coal = vec([1 if i in C else 0 for i in range(5)])
            xl = '![' + ', '.join(map(str, xv)) + ']'
            B('  have hc := h.cover %s %s %s %d (by decide)' % (hP, coal, xl, k))
            B('  rw [show (∑ l, (%s : Fin 7 → ℕ) l) = %d by decide] at hc' % (xl, tot))
            B('  simp only [Fin.sum_univ_five] at hc')
            B('  norm_num at hc')
            B('  rw [%s] at hc' % ', '.join(eqs))
            B('  push_cast at hc')
            B('  norm_num at hc')
            B('  linarith')
            stmt = '(%s : ℝ) ≤ %s' % (rhs, ' + '.join('y K%d 0' % n for _, n in ns))
        else:
            B('  have hd := hdp %s %s %s (by decide) (by decide) (by decide)' % (hP, lP, fin_set(C)))
            if len(C) == 1:
                B('  simp only [Finset.sum_singleton] at hd')
            else:
                B('  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,')
                B('    Fin.reduceEq, or_self, not_false_eq_true] at hd')
            B('  rw [%s] at hd' % ', '.join(eqs))
            B('  linarith')
            lo = ' + '.join('y K%d 0' % n for sg, n in ns if sg < 0)
            hi = ' + '.join('y K%d 0' % n for sg, n in ns if sg > 0)
            stmt = '%s ≤ %s' % (lo, hi)
        body_rows.append(('row%d' % ri, stmt, lines))
    A('')
    for p, nm in pdefs.items():
        A('def %s : FanoK3.Profile := %s' % (nm, prof(p)))
    A('')
    for nm, stmt, lines in body_rows:
        A('theorem %s (y : FanoK3.Profile → Fin 5 → ℝ) (κ : ℝ) (h : FanoK3.Admissible y κ)' % nm)
        A('    (hdp : BoolDP %d y) : %s := by' % (s, stmt))
        out.extend(lines)
        A('')
    lowr = Fr(d['lower'])
    A('/-- The certificate: `%s ≤ κ` for every rule satisfying `FanoK3.Admissible` and `BoolDP %d`. -/' % (lowr, s))
    A('theorem kappa_ge (y : FanoK3.Profile → Fin 5 → ℝ) (κ : ℝ) (h : FanoK3.Admissible y κ)')
    A('    (hdp : BoolDP %d y) : (%d / %d : ℝ) ≤ κ := by' % (s, lowr.numerator, lowr.denominator))
    for nm, _, _ in body_rows:
        A('  have %s := %s y κ h hdp' % (nm, nm))
    for n in range(len(keys)):
        A('  have n%d := h.nonneg K%d 0' % (n, n))
    A('  linarith')
    A('')
    A('end Coalition.%s' % name)
    open(outpath, 'w').write('\n'.join(out) + '\n')
    print('keys:', len(keys), 'rows:', len(body_rows), 'profiles:', len(pdefs))


if __name__ == "__main__":
    if sys.argv[1] == "solve":
        solve(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4])
    elif sys.argv[1] == "lean":
        lean(sys.argv[2], sys.argv[3], sys.argv[4])
    else:
        sys.exit(2)
