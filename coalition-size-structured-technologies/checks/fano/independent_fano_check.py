#!/usr/bin/env python3
"""Independent re-check of the 13-row certificate K3(1) >= 11/10 (Fano institution).

Standard library only. Written independently of the 18 Nov 2026 gate script (fano_lp.py):
it re-implements the Fano technology, the collineation group, the orbit keys, exact
production values (by explicit integral/half-integral packings and covers), and then

  1. realises every one of the 13 certificate rows as a concrete constraint
     (budget row at a profile, coverage row for a coalition, or a single-owner
     destruction-proofness comparison) on the 5-owner Fano institution;
  2. checks every production value used, by an explicit packing (lower bound) and
     an explicit fractional cover (upper bound);
  3. sums the rows with the stated weights and checks that every payment variable
     has a nonpositive total coefficient, the kappa coefficient is 1 and the
     right-hand side is 11/10.

Output: a JSON realisation table (used to generate the Lean file) and PASS/FAIL.
Usage: python3 -I -B independent_fano_check.py CERT.txt OUT.json
"""
import itertools, json, re, sys
from fractions import Fraction as Fr

ROWS = range(1, 8)                       # nonzero vectors of F_2^3, as integers 1..7
LINES = sorted({tuple(sorted((a, b, a ^ b))) for a in ROWS for b in ROWS if a != b})
assert len(LINES) == 7

def linear_maps():
    out = []
    for c0, c1, c2 in itertools.product(ROWS, repeat=3):
        img = [0] * 8
        for v in range(8):
            img[v] = (c0 if v & 1 else 0) ^ (c1 if v & 2 else 0) ^ (c2 if v & 4 else 0)
        if len(set(img)) == 8:
            out.append(tuple(img))
    return out
GL = linear_maps(); assert len(GL) == 168
for g in GL:   # every linear map is a collineation
    assert {tuple(sorted(g[r] for r in L)) for L in LINES} == set(LINES)

def img_mask(g, m):
    return sum(1 << (g[r] - 1) for r in ROWS if m >> (r - 1) & 1)

def key(p, i):
    """canonical (own report, sorted other reports) under GL(3,2); owner symmetry by sorting."""
    best = None
    for gi, g in enumerate(GL):
        k = (img_mask(g, p[i]), tuple(sorted(img_mask(g, p[j]) for j in range(len(p)) if j != i)))
        if best is None or k < best[0]:
            best = (k, gi)
    return best

def cap(masks):
    return tuple(sum(1 for m in masks if m >> (r - 1) & 1) for r in ROWS)

HALF = [Fr(0), Fr(1, 2), Fr(1)]
COVERS = [w for w in itertools.product(HALF, repeat=7)
          if all(sum(w[r - 1] for r in L) >= 1 for L in LINES)]

def best_packing(c):
    """largest packing with line multiplicities in {0,1/2,1,3/2,2}; exact, explicit."""
    best = (Fr(0), (Fr(0),) * 7)
    grid = [Fr(k, 2) for k in range(5)]
    for x in itertools.product(grid, repeat=7):
        if all(sum(x[j] for j, L in enumerate(LINES) if r in L) <= c[r - 1] for r in ROWS):
            if sum(x) > best[0]:
                best = (sum(x), x)
    return best

_F = {}
def F(c):
    """exact Fano packing value, certified by equal packing and cover values."""
    if c in _F:
        return _F[c]
    val, x = best_packing(c)
    w = min(COVERS, key=lambda w: sum(wr * cr for wr, cr in zip(w, c)))
    up = sum(wr * cr for wr, cr in zip(w, c))
    assert up == val, ("packing/cover gap", c, val, up)
    _F[c] = (val, x, w)
    return _F[c]

def parse_key(s):
    own, others = s.split('|')
    return (int(own, 2), tuple(int(o, 2) for o in others.split(',')))

def parse_cert(path):
    lines = open(path).read().strip().splitlines()
    head = lines[0]
    rows = []
    for ln in lines[1:]:
        if not ln.strip():
            continue
        m = re.match(r'(\S+) \* \( (.*) >= (\S+) \)', ln)
        weight, body, rhs = Fr(m.group(1)), m.group(2), Fr(m.group(3))
        terms = {}
        for t in body.split(' + '):
            c, v = t.split('*', 1)
            v = 'kappa' if v == 'kappa' else parse_key(v[2:-1])
            terms[v] = terms.get(v, 0) + int(c)
        rows.append((weight, terms, rhs))
    return head, rows

def profile_of(k):
    return (k[0],) + k[1]

def realise(terms, rhs):
    ykeys = [k for k in terms if k != 'kappa']
    if 'kappa' in terms:                                  # budget row at one profile
        K = profile_of(ykeys[0])
        val = F(cap(K))[0]
        assert terms['kappa'] == val, "kappa coefficient must equal F"
        want = {k: -c for k, c in terms.items() if k != 'kappa'}
        got = {}
        for i in range(5):
            got[key(K, i)[0]] = got.get(key(K, i)[0], 0) + 1
        assert got == want and rhs == 0
        return dict(kind='budget', profile=list(K), F=str(val))
    pos = [k for k in ykeys if terms[k] > 0]; neg = [k for k in ykeys if terms[k] < 0]
    if neg:                                               # single-owner DP comparison
        assert len(pos) == 1 and len(neg) == 1 and terms[pos[0]] == 1 and terms[neg[0]] == -1 and rhs == 0
        K = profile_of(pos[0])
        for sub in range(K[0]):
            if sub & K[0] == sub:
                L = (sub,) + K[1:]
                if key(L, 0)[0] == neg[0]:
                    return dict(kind='dp', high=list(K), low=list(L), owner=0)
        raise AssertionError("no DP realisation")
    K = profile_of(ykeys[0])                              # coverage row
    for r in range(1, 6):
        for C in itertools.combinations(range(5), r):
            if 0 not in C:
                continue
            got = {}
            for i in C:
                got[key(K, i)[0]] = got.get(key(K, i)[0], 0) + 1
            if got == terms and F(cap([K[i] for i in C]))[0] >= rhs:
                return dict(kind='cover', profile=list(K), coalition=list(C), rhs=str(rhs))
    raise AssertionError("no coverage realisation")

def main():
    head, rows = parse_cert(sys.argv[1])
    total, rhs_total, out = {}, Fr(0), []
    for weight, terms, rhs in rows:
        rec = realise(terms, rhs)
        rec['weight'] = str(weight)
        out.append(rec)
        for k, c in terms.items():
            total[k] = total.get(k, 0) + weight * c
        rhs_total += weight * rhs
    assert total.pop('kappa') == 1
    assert all(v <= 0 for v in total.values()), total
    assert rhs_total == Fr(11, 10)
    # occurrences: concrete (profile, owner) for every variable, with a group element to its key
    occ = []
    for rec in out:
        if rec['kind'] == 'budget':
            pairs = [(rec['profile'], i) for i in range(5)]
        elif rec['kind'] == 'cover':
            pairs = [(rec['profile'], i) for i in rec['coalition']]
        else:
            pairs = [(rec['high'], 0), (rec['low'], 0)]
        for p, i in pairs:
            k, gi = key(tuple(p), i)
            occ.append(dict(profile=p, owner=i, key=[k[0], list(k[1])], g=list(GL[gi])))
    vals = {}
    for rec in out:
        for p in ([rec.get('profile')] if 'profile' in rec else [rec['high'], rec['low']]):
            if 'coalition' in rec:
                c = cap([p[i] for i in rec['coalition']])
            else:
                c = cap(p)
            v, x, w = F(c)
            vals[json.dumps([p, rec.get('coalition')])] = dict(cap=c, F=str(v), packing=[str(t) for t in x], cover=[str(t) for t in w])
    res = dict(status='PASS', certificate_header=head, lower_bound='11/10', rows=out,
               leftover_payment_coefficients={str(k): str(v) for k, v in total.items() if v},
               occurrences=occ, production_values=vals, lines=LINES)
    json.dump(res, open(sys.argv[2], 'w'), indent=1)
    print('PASS: 13 rows realised on the 5-owner Fano institution; weighted sum gives kappa >= 11/10;',
          len(total), 'payment variables, all net coefficients <= 0')

if __name__ == '__main__':
    main()
