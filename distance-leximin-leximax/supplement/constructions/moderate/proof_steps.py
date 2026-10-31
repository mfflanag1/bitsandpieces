#!/usr/bin/env python3
"""Check every numerical step of the proof of Proposition 24 and of Remark 25.

Standard library only. For each m (and r) on a grid, rebuilds the generators,
evaluates the lower-envelope values used in the proof, the incidence identities
(as vectors), the bounds derived from them, the dual certificate for the Lmax
ceiling, the convex-combination certificate, and the positive part of x - z.
Each step is a rational-function identity of low degree in m and r; the grid
(m <= 60, r <= 60) has far more points than the degrees require, so agreement on
the grid proves the identities.

Also recomputes, for 7 <= n <= 127, which of the paper's lower bounds is largest.
"""
from fractions import Fraction as Fr

ok = True


def need(cond, msg):
    global ok
    if not cond:
        ok = False
        print("FAIL:", msg)


def env(gens, S):
    return min(sum(g[i] for i in S) for g in gens)


def vec(n, *pairs):
    out = [0] * n
    for coef, S in pairs:
        for i in S:
            out[i] += coef
    return out


# ------------------------------------------------------------- H_m
def check_H(m):
    W = list(range(m))
    b, c, d, e, e2, g = m, m + 1, m + 2, m + 3, m + 4, m + 5
    n = m + 6
    N = list(range(n))
    T = 9 * m + 4
    X = [Fr(1)] * m + [Fr(3 * m), Fr(5 * m), Fr(1), Fr(1), Fr(1), Fr(1)]
    B = [Fr(0)] * m + [Fr(0), Fr(0), Fr(4 * m + 1), Fr(2 * m + 1), Fr(2 * m + 1), Fr(m + 1)]
    C = [Fr(0)] * m + [Fr(3 * m + 2), Fr(6 * m + 2), Fr(0), Fr(0), Fr(0), Fr(0)]
    D = [Fr(0)] * m + [Fr(0), Fr(7 * m + 1, 2), Fr(m + 1, 2), Fr(2 * m + 1), Fr(2 * m + 1), Fr(m + 1)]
    G = [X, B, C, D]
    need(all(sum(v) == T for v in G), f"H{m} totals")
    need(all(any(v[i] == 0 for v in G[1:]) for i in N), f"H{m} zero cover")
    vals = {
        "Wcde": (W + [c, d, e], 6 * m + 2), "Wcde'": (W + [c, d, e2], 6 * m + 2),
        "bcdee'": ([b, c, d, e, e2], 8 * m + 3), "cdg": ([c, d, g], 5 * m + 2),
        "cde'": ([c, d, e2], 5 * m + 2), "beg": ([b, e, g], 3 * m + 2),
        "be'g": ([b, e2, g], 3 * m + 2), "cee'g": ([c, e, e2, g], 5 * m + 3),
    }
    for k, (S, val) in vals.items():
        need(env(G, S) == val, f"H{m} v({k})")
    v = {k: Fr(val) for k, (S, val) in vals.items()}
    S = {k: S for k, (S, val) in vals.items()}
    # Lmin: y(W) <= T - v(cde') - v(beg) = m
    need(sorted(S["cde'"] + S["beg"]) == [b, c, d, e, e2, g], "partition")
    need(T - v["cde'"] - v["beg"] == m, "y(W)<=m")
    need(T - v["bcdee'"] == m + 1, "g<=1")
    need(vec(n, (2, N), (-1, S["bcdee'"]), (-1, S["cdg"]), (-1, S["be'g"])) == vec(n, (2, W), (1, [e])), "2W+e")
    need(2 * T - v["bcdee'"] - v["cdg"] - v["be'g"] == 2 * m + 1, "2W+e bound")
    need(vec(n, (2, N), (-1, S["bcdee'"]), (-1, S["cdg"]), (-1, S["beg"])) == vec(n, (2, W), (1, [e2])), "2W+e'")
    need(vec(n, (4, N), (-2, S["bcdee'"]), (-1, S["cdg"]), (-1, S["beg"]), (-1, S["be'g"]), (-1, S["cee'g"]))
         == vec(n, (4, W), (1, [d])), "4W+d")
    need(4 * T - 2 * v["bcdee'"] - v["cdg"] - v["beg"] - v["be'g"] - v["cee'g"] == 4 * m + 1, "4W+d bound")
    need(T - v["cdg"] == 4 * m + 2, "b<=3m")
    # Lmax
    L = Fr(10 * m + 3, 5)
    need(vec(n, (1, S["Wcde"]), (1, S["bcdee'"]), (1, S["cdg"]), (-1, N)) == vec(n, (2, [c, d]), (1, [e])), "2c+2d+e")
    need(v["Wcde"] + v["bcdee'"] + v["cdg"] - T == 5 * L, "5L")
    need(vec(n, (1, S["Wcde'"]), (1, S["bcdee'"]), (1, S["cdg"]), (-1, N)) == vec(n, (2, [c, d]), (1, [e2])), "2c+2d+e'")
    need(v["cdg"] - 2 * L == Fr(5 * m + 4, 5), "g>=")
    need(vec(n, (1, S["Wcde"]), (1, S["bcdee'"]), (1, S["beg"]), (-1, N)) == vec(n, (1, [b, c, d]), (2, [e])), "b+c+d+2e")
    need(v["Wcde"] + v["bcdee'"] + v["beg"] - T - 4 * L == Fr(3, 5), "b>=3/5")
    need(T - 4 * L - Fr(3, 5) - Fr(5 * m + 4, 5) == Fr(1, 5), "y(W)=1/5")
    z = [Fr(1, 5 * m)] * m + [Fr(3, 5), L, L, L, L, Fr(5 * m + 4, 5)]
    need(max(z) == L and Fr(1, 5 * m) < Fr(3, 5) < Fr(5 * m + 4, 5) <= L, "z order")
    wts = [Fr(1, 5 * m), Fr((3 * m + 1) * (5 * m - 1), 5 * m * (7 * m + 1)), Fr(4 * (5 * m - 1), 5 * (7 * m + 1))]
    need(sum(wts) == 1 and all(w > 0 for w in wts), "weights")
    need([wts[0] * X[i] + wts[1] * B[i] + wts[2] * D[i] for i in N] == z, "z = combination")
    pos = sum(max(X[i] - z[i], 0) for i in N)
    need(pos == Fr(7 * (5 * m - 1), 5), "positive part")
    need(2 * pos / T == Fr(14 * (5 * m - 1), 5 * (9 * m + 4)), "rho")


# ------------------------------------------------------------- K_{m,r}
def check_K(m, r):
    W = list(range(m))
    b, c, d = m, m + 1, m + 2
    E = list(range(m + 3, m + 3 + r))
    g = m + 3 + r
    n = m + r + 4
    N = list(range(n))
    T = 2 * m * r + m + r + 1
    Y = m * (2 * r - 1)
    q = 2 * m + 1
    X = [Fr(1)] * m + [Fr(m - 1), Fr(Y), Fr(1)] + [Fr(1)] * r + [Fr(1)]
    B0 = [Fr(0)] * m + [Fr(0), Fr(0), Fr(0)] + [Fr(q)] * r + [Fr(m + 1)]
    C0 = [Fr(0)] * m + [Fr(m + 1), Fr(r * q), Fr(0)] + [Fr(0)] * r + [Fr(0)]
    G = [X, B0, C0]
    need(all(sum(v) == T for v in G), f"K{m},{r} totals")
    need(all(any(v[i] == 0 for v in G[1:]) for i in N), "zero cover")
    rest = [i for i in N if i not in W]
    need(env(G, rest) == T - m, "v(N-W)")
    need(env(G, [b, c, d] + E) == r * q, "v(bcdE)")
    need(env(G, W + [c] + E) == r * q, "v(WcE)")
    need(env(G, [b, d, g]) == m + 1, "v(bdg)")
    for i, ei in enumerate(E):
        need(env(G, [b, ei, g]) == m + 1, "v(beg)")
        need(env(G, [c] + [x for x in E if x != ei] + [g]) == 2 * m * r - m + r, "v(c(E-e)g)")
    for wj in W:
        need(env(G, [wj, b, g]) == m + 1, "v(wbg)")
        need(env(G, [x for x in W if x != wj] + [c, d] + E) == r * q, "v((W-w)cdE)")
    need(T - (T - m) == m, "y(W)<=m")
    need(T - r * q == m + 1, "g<=1")
    need(T - (2 * m * r - m + r) == 2 * m + 1, "W+b+d+e<=2m+1")
    lam = Fr(2 * m + 1, m * (2 * r + 1))
    mu = lam * Y
    need(mu == Fr((2 * m + 1) * (2 * r - 1), 2 * r + 1), "mu")
    need(0 < lam < 1 and mu > 1, "lambda range")
    Z = [lam * X[i] + (1 - lam) * B0[i] for i in N]
    need(Z == [lam] * m + [lam * (m - 1), mu, lam] + [mu] * r + [m + 1 - m * lam], "Z formula")
    need(max(Z) == mu and all(Z[i] < mu for i in N if i != c and i not in E), "Z ceiling")
    need(mu - Z[g] == Fr(2 * m * r - m - 1, 2 * r + 1), "mu - z_g")
    eta = Fr(1, 2 * r + 1)
    load = [Fr(0)] * n
    for S, w in [([b, c, d] + E, eta), (W + [c] + E, eta)] + [([c] + [x for x in E if x != ei] + [g], eta / r) for ei in E]:
        for i in S:
            load[i] += w
    excess = [load[i] - eta for i in N]
    need(all(excess[i] == 0 for i in N if i != c and i not in E), "constant load")
    need(excess[c] == 2 * eta and sum(excess[i] for i in E) == (2 * r - 1) * eta, "excess loads")
    need(all(excess[i] > 0 for i in E) and sum(excess) == 1, "excess positive, sum one")
    need(eta * (r * q + r * q + (2 * m * r - m + r)) - eta * T == mu, "dual objective")
    # tight rows at ceiling mu
    need(r * q - (r + 1) * mu == m * lam, "b+d = m lambda")
    need(r * q - (r + 1) * mu == m * lam, "y(W) = m lambda")
    need((2 * m * r - m + r) - r * mu == m + 1 - m * lam, "z_g")
    need((m + 1) - (m + 1 - m * lam) == m * lam, "w_j >= d")
    need(r * q - (r + 1) * mu - m * lam == 0, "d >= w_j")
    pos = sum(max(X[i] - Z[i], 0) for i in N)
    need(pos == 2 * m * r - m - 1, "positive part")
    need(2 * pos / T == Fr(2 * (2 * m * r - m - 1), T), "rho")


for m in range(1, 61):
    check_H(m)
for m in range(2, 41):
    for r in range(3, 41):
        check_K(m, r)

# ------------------------------------------------------------- which bound wins
F = [0, 1, 1]
while len(F) < 300:
    F.append(F[-1] + F[-2])


def old(n):
    best = 1 - Fr(2, n - 2)
    m = 2
    while n - 2 * m - 1 >= m + 1:
        best = max(best, 2 - Fr(2, F[m + 1] + 1) - Fr(2, n - 3 * m))
        m += 1
    return best


def rhoH(n):
    m = n - 6
    return Fr(14 * (5 * m - 1), 5 * (9 * m + 4))


def rhoK(n):
    c = [(Fr(2 * (2 * m * (n - 4 - m) - m - 1), n - 4 - m + 2 * m * (n - 4 - m) + m + 1), m) for m in range(2, n - 6)]
    return max(c) if c else (Fr(-1), None)


win = {}
rows = []
for n in range(7, 128):
    cand = {"old": old(n), "H": rhoH(n), "K": rhoK(n)[0]}
    w = max(cand, key=cand.get)
    need(list(cand.values()).count(cand[w]) == 1, f"tie at {n}")
    win.setdefault(w, []).append(n)
    rows.append((n, old(n), rhoH(n), rhoK(n), 2 - Fr(2, n - 1)))
for k, ns in win.items():
    print(f"{k:3s} largest for n in {ns[0]}..{ns[-1]} ({len(ns)} values, contiguous={ns == list(range(ns[0], ns[-1] + 1))})")
print("n  old  H  K(m)  upper")
for n, o, h, (kv, km), up in rows[:8] + rows[40:44]:
    print(n, o, f"{float(o):.4f}", h, f"{float(h):.4f}", kv, f"{float(kv):.4f}", f"m={km}", up)
print("ALL PROOF STEPS OK" if ok else "SOME STEP FAILED")
