"""Referee independent check (no shared code). Exact Fraction two-phase simplex (Bland)."""
from fractions import Fraction as F
from itertools import combinations

def simplex(A, b, c):
    """min c.x s.t. A x = b, x >= 0. Returns ('inf',None) | ('opt',val,x) | ('unb',None)."""
    m, nv = len(A), len(A[0])
    A = [r[:] for r in A]; b = b[:]
    for i in range(m):
        if b[i] < 0: A[i] = [-a for a in A[i]]; b[i] = -b[i]
    # tableau with artificials
    T = [A[i] + [F(1) if j == i else F(0) for j in range(m)] + [b[i]] for i in range(m)]
    basis = [nv + i for i in range(m)]
    def run(cost):
        while True:
            # reduced costs
            cb = [cost[basis[i]] for i in range(m)]
            ent = None
            for j in range(len(cost)):
                if j in basis: continue
                rc = cost[j] - sum(cb[i] * T[i][j] for i in range(m))
                if rc < 0: ent = j; break
            if ent is None: return 'opt'
            best = None
            for i in range(m):
                if T[i][ent] > 0:
                    r = T[i][-1] / T[i][ent]
                    if best is None or r < best[0] or (r == best[0] and basis[i] < basis[best[1]]): best = (r, i)
            if best is None: return 'unb'
            i = best[1]; p = T[i][ent]; T[i] = [t / p for t in T[i]]
            for k in range(m):
                if k != i and T[k][ent] != 0:
                    f = T[k][ent]; T[k] = [a - f * bb for a, bb in zip(T[k], T[i])]
            basis[i] = ent
    c1 = [F(0)] * nv + [F(1)] * m
    run(c1)
    if sum(T[i][-1] for i in range(m) if basis[i] >= nv) > 0: return ('inf', None)
    # drive out artificials at zero level
    for i in range(m):
        if basis[i] >= nv:
            for j in range(nv):
                if T[i][j] != 0 and j not in basis:
                    p = T[i][j]; T[i] = [t / p for t in T[i]]
                    for k in range(m):
                        if k != i and T[k][j] != 0:
                            f = T[k][j]; T[k] = [a - f * bb for a, bb in zip(T[k], T[i])]
                    basis[i] = j; break
    c2 = c + [F(10**9) * 0 + F(0)] * m
    # forbid artificials re-entering: give them huge cost
    c2 = c + [F(10**12)] * m
    if run(c2) == 'unb': return ('unb', None)
    x = [F(0)] * (nv + m)
    for i in range(m): x[basis[i]] = T[i][-1]
    assert all(x[nv + i] == 0 for i in range(m))
    return ('opt', sum(ci * xi for ci, xi in zip(c, x[:nv])), x[:nv])

def lp_core(v, n, U, obj, extra=()):
    """min obj.x over core of v|_U (x indexed by players in U). extra: list of (coef dict, rhs) >= rows.
    Returns status, value, point."""
    P = [i for i in range(n) if U >> i & 1]; k = len(P)
    rows, rhs = [], []
    subs = [S for S in range(1, 1 << n) if S & U == S and S != U]
    for S in subs:
        rows.append(([F(1) if S >> P[j] & 1 else F(0) for j in range(k)], v[S]))
    nineq = len(rows) + len(extra)
    for coef, r in extra: rows.append(([F(coef.get(P[j], 0)) for j in range(k)], F(r)))
    A, b = [], []
    for t, (a, r) in enumerate(rows):
        A.append(a + [-q for q in a] + [F(-1) if s == t else F(0) for s in range(nineq)]); b.append(r)
    one = [F(1)] * k
    A.append(one + [-q for q in one] + [F(0)] * nineq); b.append(v[U])
    c = [F(obj.get(P[j], 0)) for j in range(k)]; c = c + [-q for q in c] + [F(0)] * nineq
    st = simplex(A, b, c)
    if st[0] != 'opt': return st[0], None, None
    x = st[2]; pt = {P[j]: x[j] - x[k + j] for j in range(k)}
    # exact verification
    assert sum(pt.values()) == v[U]
    for S in subs: assert sum(pt[i] for i in P if S >> i & 1) >= v[S]
    return 'opt', st[1], pt

def TB(v, n): return all(lp_core(v, n, U, {})[0] == 'opt' for U in range(1, 1 << n))
def box(v, n):
    N = (1 << n) - 1
    return [(lp_core(v, n, N, {i: 1})[1], -lp_core(v, n, N, {i: -1})[1]) for i in range(n)]
def exact(v, n):
    N = (1 << n) - 1
    return all(lp_core(v, n, N, {i: 1 for i in range(n) if S >> i & 1})[1] == v[S] for S in range(1, N))

def h(s):
    s &= 15; k = bin(s).count('1')
    if k <= 1: return F(0)
    if k == 2: return F(0) if s in (3, 12) else F(1)
    return F(1) if k == 3 else F(2)

def selector_feasible(games, n, raises):
    """games: list of dicts; raises: list of (a,b,S): games[b] = games[a] + d 1_S, d>0.
    Exact LP feasibility of a monotone selection: stacked core constraints + monotone rows."""
    N = (1 << n) - 1; G = len(games); nx = G * n
    rows = []
    for g, v in enumerate(games):
        for S in range(1, N):
            rows.append(({g * n + i: 1 for i in range(n) if S >> i & 1}, v[S], '>='))
        rows.append(({g * n + i: 1 for i in range(n)}, v[N], '='))
    for a, bb, S in raises:
        diff = [T for T in range(1, N + 1) if games[a][T] != games[bb][T]]
        assert diff == [S] and games[bb][S] > games[a][S], (diff, S)
        for i in range(n):
            if S >> i & 1: rows.append(({bb * n + i: 1, a * n + i: -1}, 0, '>='))
    nin = sum(1 for r in rows if r[2] == '>=')
    A, b = [], []; t = 0
    for coef, r, kind in rows:
        a = [F(coef.get(j, 0)) for j in range(nx)]
        sl = [F(0)] * nin
        if kind == '>=': sl[t] = F(-1); t += 1
        A.append(a + [-q for q in a] + sl); b.append(F(r))
    return simplex(A, b, [F(0)] * (2 * nx + nin))[0] == 'opt'

for n in range(4, 8):
    N = (1 << n) - 1; Z = sum(1 << p for p in range(4, n))
    v = {S: h(S) for S in range(N + 1)}
    out = {'base_TB': TB(v, n), 'base_exact': exact(v, n), 'base_box': box(v, n) == [(0, 1)] * 4 + [(0, 0)] * (n - 4)}
    ws = []
    for l in range(4):
        R = (15 & ~(1 << l)) | Z; w = dict(v); assert w[R] == 1; w[R] = F(2); ws.append((R, w))
        bx = box(w, n)
        p = [0, 0, 1, 1] if l < 2 else [1, 1, 0, 0]
        out[f'w{l+1}'] = (TB(w, n), exact(w, n), bx == [(q, q) for q in p + [0] * (n - 4)])
    out['sel_all5'] = selector_feasible([v] + [w for _, w in ws], n, [(0, l + 1, ws[l][0]) for l in range(4)])
    out['sel_v_w2_w4'] = selector_feasible([v, ws[1][1], ws[3][1]], n, [(0, 1, ws[1][0]), (0, 2, ws[3][0])])
    # sanity: each single pair alone IS feasible (so contradiction needs two raises)
    out['sel_pairs'] = [selector_feasible([v, ws[l][1]], n, [(0, 1, ws[l][0])]) for l in range(4)]
    out['sel_v_w1_w2'] = selector_feasible([v, ws[0][1], ws[1][1]], n, [(0, 1, ws[0][0]), (0, 2, ws[1][0])])
    if n >= 5:
        for T in (14, 13, 11, 7):
            u = dict(v); u[T] = F(2)
            out.setdefault('tripleonly', []).append((lp_core(u, n, N, {})[0], TB(u, n), lp_core(u, n, T | Z, {})[0]))
    print(n, out, flush=True)

# Young / CP Table 3 transcription (as in step1_recheck.py)
hh = F(3, 2)
X = [[0,100,0,100,100],[100,100,hh,100,hh],[1,1,1,100,100],[0,0,100,0,100],[0,0,100,100,0],[3,100,3,3,100],
     [0,100,hh,100,hh],[0,100,100,0,0],[100,0,0,0,100],[100,0,hh,100,hh],[100,3,100,3,3],[100,100,hh,0,hh],
     [3,0,3,3,100],[0,0,3,100,0],[2,5,100,3,2],[3,100,3,3,0],[100,3,0,3,3],[3,0,0,6,3],[0,4,2,7,1]]
X = [[F(a) for a in r] for r in X]; Y = [r[:] for r in X]; Y[18][1] -= 3
n = 5; N = 31
ml = lambda M: {S: min(sum(r[p] for p in range(n) if S >> p & 1) for r in M) if S else F(0) for S in range(N + 1)}
w, v = ml(X), ml(Y)
print('diff', [(S, v[S], w[S]) for S in range(N + 1) if v[S] != w[S]])
v1 = dict(v); v1[N] = w[N]
print('Young TB v,v1,w', TB(v, n), TB(v1, n), TB(w, n), 'exact', exact(v, n), exact(v1, n), exact(w, n))
print('box v', box(v, n), 'box w', box(w, n))
print('selector v->v1->w feasible?', selector_feasible([v, v1, w], n, [(0, 1, N), (1, 2, 27)]))
v2 = dict(v); v2[27] = w[27]
print('v2 (raise 1245 first) core:', lp_core(v2, n, N, {})[0])
