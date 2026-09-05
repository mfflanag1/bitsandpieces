"""Independent exact check of the worths, leximin allocations, slacks, tight
splits and indecomposability claims displayed in the paper.

Written separately from the programs in src/ and verifiers/; it imports none of them.
Exact rational arithmetic throughout: worths with fractions.Fraction, linear
programs with z3's exact LRA optimizer.  Run: python3 independent_check/check_manuscript_claims.py
"""
from fractions import Fraction as F
from itertools import combinations
import sys
import z3

FAIL = []


def ok(cond, msg):
    print(("  [OK ] " if cond else "  [BAD] ") + msg)
    if not cond:
        FAIL.append(msg)


def envelope(rows, n):
    tot = {sum(r) for r in rows}
    assert len(tot) == 1, "rows must share a total"
    assert all(x >= 0 for r in rows for x in r)
    v = {}
    for mask in range(1 << n):
        v[mask] = min(sum(r[i] for i in range(n) if mask >> i & 1) for r in rows)
    return v


def mask(idx):
    m = 0
    for i in idx:
        m |= 1 << i
    return m


def val(z):
    return F(z.numerator_as_long(), z.denominator_as_long())


def opt(n, v, extra, obj, maximize=True):
    o = z3.Optimize()
    x = [z3.Real(f"x{i}") for i in range(n)]
    full = (1 << n) - 1
    o.add(z3.Sum(x) == v[full])
    for m in range(1, full):
        o.add(z3.Sum([x[i] for i in range(n) if m >> i & 1]) >= v[m])
    for c in extra(x):
        o.add(c)
    e = obj(x)
    h = o.maximize(e) if maximize else o.minimize(e)
    r = o.check()
    if r != z3.sat:
        return None
    return val(o.model().eval(e, model_completion=True))


def lmin(n, v):
    """Staged leximin: maximise the common floor of unpinned players, then pin
    every unpinned player whose maximum at that floor equals the floor."""
    fixed = {}
    while len(fixed) < n:
        o = z3.Optimize()
        x = [z3.Real(f"x{i}") for i in range(n)]
        t = z3.Real("t")
        full = (1 << n) - 1
        o.add(z3.Sum(x) == v[full])
        for m in range(1, full):
            o.add(z3.Sum([x[i] for i in range(n) if m >> i & 1]) >= v[m])
        for i, a in fixed.items():
            o.add(x[i] == a)
        for i in range(n):
            if i not in fixed:
                o.add(x[i] >= t)
        o.maximize(t)
        assert o.check() == z3.sat
        tv = val(o.model().eval(t))
        pinned = []
        for j in range(n):
            if j in fixed:
                continue
            mj = opt(n, v, lambda x, tv=tv: [x[i] == a for i, a in fixed.items()]
                     + [x[i] >= tv for i in range(n) if i not in fixed],
                     lambda x, j=j: x[j])
            if mj == tv:
                pinned.append(j)
        assert pinned
        for j in pinned:
            fixed[j] = tv
    return [fixed[i] for i in range(n)]


def decomposable(n, v):
    for k in range(1, n // 2 + 1):
        for part in combinations(range(n), k):
            n1 = mask(part)
            n2 = ((1 << n) - 1) ^ n1
            if all(v[s] == v[s & n1] + v[s & n2] for s in range(1 << n)):
                return True
    return False


def exact_by_lp(n, v):
    full = (1 << n) - 1
    for m in range(1, full):
        mn = opt(n, v, lambda x: [], lambda x, m=m: z3.Sum([x[i] for i in range(n) if m >> i & 1]),
                 maximize=False)
        if mn != v[m]:
            return False
    return True


def common(name, rows, n, phi, H, slackclaim=None, check_indec=True):
    v = envelope(rows, n)
    ok(all(any(r[i] == 0 for r in rows) for i in range(n)), f"{name}: every coordinate vanishes in a row (zero-normalized)")
    L = lmin(n, v)
    ok(L == [F(p) for p in phi], f"{name}: Lmin = {[str(a) for a in L]} (claimed {phi})")
    s = sum(phi[i] for i in H) - v[mask(H)]
    ok(s > 0 and (slackclaim is None or s == slackclaim), f"{name}: slack of H = {s}")
    lo = [phi[i] for i in range(n) if i not in H]
    ok(max(lo) < min(phi[i] for i in H), f"{name}: H is the richer side of a cut")
    if check_indec:
        ok(not decomposable(n, v), f"{name}: indecomposable")
    return v


def fam1(m):
    n = m + 1; r = m
    e = lambda i: [1 if k == i else 0 for k in range(n)]
    add = lambda *vs: [sum(c) for c in zip(*vs)]
    sc = lambda a, w: [a * t for t in w]
    g1 = add(sc(m - 1, e(3)), sc(m - 1, e(r)))
    g2 = add(sc(m - 1, e(2)), sc(m - 1, e(3)))
    g3 = add(e(0), e(1), e(2), sc(m - 4, e(4)) if m >= 5 else [0] * n, sc(m - 1, e(r)))
    g4 = [1] * m + [m - 2]
    v = common(f"F1 m={m}", [g1, g2, g3, g4], n, g4, [r])
    # players 1..m are indices 0..m-1; displayed worths
    ok(v[mask([2, r])] == m - 1 and v[mask([3, r])] == m - 1, f"F1 m={m}: v(3r)=v(4r)=m-1")
    ok(all(v[mask([i, 3])] == 1 for i in (0, 1, 2)), f"F1 m={m}: v(14)=v(24)=v(34)=1")
    if m >= 5:
        ok(v[mask([3, 4])] == min(m - 4, 2), f"F1 m={m}: v(45)=min(m-4,2)")
    if m == 6:
        ok(v[mask([2, 3, 4, r])] == 7 and v[mask([2, 3, 4, r, 5])] == 8, f"F1 m=6: v(345r)=7<8=v(3456r)")
    if m >= 7:
        ok(all(v[mask([3, 4, j])] == 3 for j in range(5, m)), f"F1 m={m}: v(45j)=3")


def fam2(m, h):
    rho = h - 2; D = rho * (rho - 1)
    # indices: p1=0,p2=1,Q=2..m-1, a=m, b=m+1, K=m+2..m+h-1
    n = m + h; p1, p2 = 0, 1; Q = list(range(2, m)); a, b = m, m + 1; K = list(range(m + 2, m + h))
    def row(d):
        r = [0] * n
        for i, c in d.items():
            r[i] += c
        return r
    u = row({p2: D, **{j: D for j in Q}, a: 3 * D, b: 3 * D, **{k: (2 * rho - 1) * (rho - 1) for k in K}})
    z = row({p1: 4 * D, **{j: D for j in Q}, **{k: 2 * (rho * rho - 1) for k in K}})
    ws = [row({p1: D, **{j: D for j in Q}, a: 3 * D, b: 3 * D, **{k2: rho * (2 * rho - 1) for k2 in K if k2 != k}}) for k in K]
    phi = [D] * m + [2 * D] * h
    qs = [[phi[i] + (D if i == p1 else 0) - (D if i == j else 0) for i in range(n)] for j in Q]
    rows = [u, z] + ws + [phi] + qs
    v = common(f"F2 m={m} h={h}", rows, n, phi, [a, b] + K, check_indec=(n <= 9))
    H = [a, b] + K
    ok(max(r[p2] for r in rows) == D, f"F2 m={m} h={h}: max_g g_p2 = D")
    ok(v[mask([b] + K)] == 2 * D * (h - 1) and v[mask([a] + K)] == 2 * D * (h - 1), f"F2: v(H-a)=v(H-b)=2D(h-1)")
    ok(all(v[mask([p1, a, b] + [k2 for k2 in K if k2 != k])] == D * (2 * h - 1) for k in K), f"F2: v(p1 a b K-k)=D(2h-1)")
    ok(v[mask(H)] == 2 * D * (h - 1), f"F2: v(H)=2D(h-1)")
    ok(all(v[mask([p1, i])] == D for i in [p2] + Q + K) and v[mask([p1, a])] == 3 * D == v[mask([p1, b])], f"F2: pair worths of p1")


def fam3(m, h):
    # p1=0,p2=1,p3=2,Q=3..m-1, H=r1..rh = m..m+h-1
    n = m + h; Q = list(range(3, m)); H = list(range(m, m + h)); r1, rh = H[0], H[-1]
    def row(d):
        r = [0] * n
        for i, c in d.items():
            r[i] += c
        return r
    A = row({0: 2, 2: 3, **{j: 1 for j in Q}, r1: 5, **{x: 3 for x in H if x not in (r1, rh)}})
    B = row({1: 2, 2: 1, **{j: 1 for j in Q}, r1: 4, **{x: 3 for x in H if x != r1}})
    C = row({**{j: 1 for j in Q}, rh: 3 * h + 4})
    phi = row({0: 1, 1: 1, 2: 2, **{j: 1 for j in Q}, **{x: 3 for x in H}})
    qs = [[phi[i] + (1 if i == 0 else 0) - (1 if i == j else 0) for i in range(n)] for j in Q]
    rows = [A, B, C, phi] + qs
    v = common(f"F3 m={m} h={h}", rows, n, phi, H, slackclaim=1, check_indec=(n <= 9))
    ok(all(max(r[j] for r in rows) == 1 for j in Q), "F3: max g_j = 1 on Q")
    ok(v[mask(H + [2])] == 3 * h + 2 and v[mask(H + [0])] == 3 * h + 1 and v[mask(H)] == 3 * h - 1, "F3: v(H+p3), v(H+p1), v(H)")
    if not Q:
        ok(v[mask([0, rh])] == 2 and v[mask([2, rh])] == 3 and all(v[mask([x, rh])] >= 3 for x in H[:-1]), "F3 Q empty: pair worths")
        ok(v[mask([0, 2, rh])] == 4 and v[mask([0, 1, 2, rh])] == 5, "F3 Q empty: v(p1p3rh)=4<5")
    else:
        ok(all(v[mask([Q[0], i])] >= 1 for i in range(n) if i != Q[0]), "F3: a member of Q has positive pair worth with all")
    return v


def famA(p, q):
    n = p + q + 2; P = list(range(p)); Qs = list(range(p, p + q)); f, g = p + q, p + q + 1
    Pi = [2, 2] + [1] * (p - 2); Sig = [0, 2] + [1] * (q - 2); Sig2 = [0, 4] + [1] * (q - 2)
    A0 = [1] * (p + q) + [2, 2]; A1 = Pi + Sig + [0, 2]; A2 = Pi + Sig2 + [0, 0]
    A3 = []
    for i in range(p):
        pp = [1] * p; pp[i] = 0; pp[(i + 1) % p] = 2
        A3.append(pp + Sig + [2, 2])
    A4 = []
    for j in range(1, q):
        qq = [1] * q; qq[0] = 0; qq[j] = 0
        A4.append(Pi + qq + [0, 4])
    rows = [A0, A1, A2] + A3 + A4
    v = common(f"FamA p={p} q={q}", rows, n, A0, [f, g], slackclaim=4, check_indec=False)
    ok(v[mask(P + [f])] == p + 2 and v[mask(Qs + [g])] == q + 2, "FamA: P+f and Q+g tight")
    ok(all(max(r[Qs[0]] + r[i] for r in rows) == 2 for i in P), "FamA: max(A_y1 + A_xi) = 2")
    ok(v[mask(P + [g])] == p + 2 and v[mask([f, g])] == 0, "FamA: v(P+g)=p+2, v(fg)=0")


def famB(q):
    n = q + 3; a = 0; Y = list(range(1, q + 1)); f, g = q + 1, q + 2
    B0 = [1] + [1] * q + [q - 1, q - 1]
    B1 = [0] + [q, q - 1] + [0] * (q - 2) + [q, 0]
    B2 = [q] + [0, q - 1] + [0] * (q - 2) + [0, q]
    B3 = [1] + [1, 0] + [1] * (q - 2) + [q - 1, q]
    rows = [B0, B1, B2, B3]
    v = common(f"FamB q={q}", rows, n, B0, [f, g], slackclaim=q - 2, check_indec=False)
    ok(v[mask([a, f])] == q and v[mask(Y + [g])] == 2 * q - 1, "FamB: {a,f} and Q+g tight")
    ok(max(sum(r[y] for y in Y[1:]) for r in rows) == q - 1, "FamB: max B(Q-y1) = q-1")
    ok(max(r[a] + sum(r[y] for y in Y if y != Y[1]) for r in rows) == q, "FamB: max B_a+B(Q-y2) = q")
    ok(v[mask([f, g])] == q, "FamB: v(fg)=q")


def example_mono():
    n = 5
    tab = {"12": 106, "13": 136, "123": 136, "14": 161, "124": 161, "34": 176, "234": 176,
           "134": 297, "1234": 297, "15": 242, "125": 242, "35": 242, "235": 242, "135": 393,
           "1235": 484, "45": 176, "245": 176, "145": 418, "1245": 418, "345": 418, "2345": 418,
           "1345": 534}
    v = {m: 0 for m in range(1 << n)}
    for k, w in tab.items():
        v[mask([int(c) - 1 for c in k])] = w
    v[(1 << n) - 1] = 660
    ok(exact_by_lp(n, v), "Ex mono: base game exact (LP at all 30 proper coalitions)")
    phi = lmin(n, v)
    ok(phi == [121, 121, 121, 146, 151], f"Ex mono: Lmin(v) = {[str(a) for a in phi]}")
    s = lambda S, x, w: sum(x[i] for i in S) - w[mask(S)]
    ok(s([3, 4], phi, v) == 121 and s([4], phi, v) == 151, "Ex mono: s({4,5})=121, s({5})=151")
    S = [0, 2, 3, 4]
    ok(s(S, phi, v) == 5, "Ex mono: s_phi(S)=5 for S=1345")
    v2 = dict(v); v2[mask(S)] += 20
    ok(exact_by_lp(n, v2), "Ex mono: bumped game exact")
    phi2 = lmin(n, v2)
    ok(phi2 == [136, 106, 136, 141, 141], f"Ex mono: Lmin(v') = {[str(a) for a in phi2]}")
    W = [i + 1 for i in S if phi2[i] < phi[i]]
    ok(W == [4, 5], f"Ex mono: W = {W}")
    ok(s([3], phi, v) == 146, "Ex mono: s({4}) = 146")


def example_five():
    rows = [[2, 0, 3, 5, 0], [0, 2, 1, 4, 3], [0, 0, 0, 0, 10], [1, 1, 2, 3, 3]]
    v = common("Ex five", rows, 5, [1, 1, 2, 3, 3], [3, 4], slackclaim=1)
    ok(v[mask([3, 4])] == 5, "Ex five: v({4,5}) = 5")


if __name__ == "__main__":
    print("Proposition (one richer player)")
    for m in range(4, 9):
        fam1(m)
    print("Proposition (two or more poorer, four or more richer)")
    for m, h in [(2, 4), (3, 4), (2, 5), (4, 4), (2, 6), (3, 5)]:
        fam2(m, h)
    print("Proposition (three or more poorer, two or more richer)")
    for m in range(3, 6):
        for h in range(2, 5):
            fam3(m, h)
    print("Family A / Family B")
    for p in (2, 3, 4):
        for q in (2, 3, 4):
            if p + q + 2 <= 9:
                famA(p, q)
    for q in range(3, 7):
        famB(q)
    print("Examples")
    example_five()
    example_mono()
    print()
    print("FAILURES:", len(FAIL))
    for f in FAIL:
        print("  ", f)
    sys.exit(1 if FAIL else 0)
