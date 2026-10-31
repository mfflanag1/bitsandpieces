#!/usr/bin/env python3
"""Exact check of the two families of Proposition 24 (Section 7 of the paper).

Standard library only. Each game is rebuilt from the generator vectors of
Proposition 24 (family (a), v_m with n = m+6; family (b), w_{m,r} with
n = m+r+4); v(S) is the minimum of the generator sums over S. Both selections
are computed from scratch: staged lexicographic LPs over the full core
(all 2^n - 2 proper coalitions), solved by an exact rational simplex with
Bland's rule and cutting planes (solve on an active row set, add the most
violated coalition, repeat until no coalition is violated). It imports
nothing from the other programs in this package.

Controls: the two-generator games G(p,k) at (2,3), (2,4), (3,3), (3,4) against
the closed form rho = 2(p(k-1)-1)/(k(p+1)); G(2,3) is the six-player game of
Proposition 19(b). Output: output/moderate_selectors.json.
"""
import json
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path


# ---------------------------------------------------------------- simplex
def simplex_max(c, rows, nvar):
    """Maximize c.x subject to rows (coef list, sense, rhs), x >= 0.

    Exact two-phase tableau simplex with Bland's rule. Returns (value, x).
    Raises if infeasible or unbounded."""
    m = len(rows)
    norm = []
    for a, s, b in rows:
        a = [Fr(v) for v in a]
        b = Fr(b)
        if b < 0:
            a = [-v for v in a]
            b = -b
            s = {"<=": ">=", ">=": "<=", "=": "="}[s]
        norm.append((a, s, b))
    nslack = sum(1 for _, s, _ in norm if s != "=")
    nart = sum(1 for _, s, _ in norm if s != "<=")
    ncol = nvar + nslack + nart
    T = []
    basis = []
    si = nvar
    ai = nvar + nslack
    art_cols = []
    for a, s, b in norm:
        row = a + [Fr(0)] * (nslack + nart) + [b]
        if s == "<=":
            row[si] = Fr(1)
            basis.append(si)
            si += 1
        elif s == ">=":
            row[si] = Fr(-1)
            si += 1
            row[ai] = Fr(1)
            basis.append(ai)
            art_cols.append(ai)
            ai += 1
        else:
            row[ai] = Fr(1)
            basis.append(ai)
            art_cols.append(ai)
            ai += 1
        T.append(row)

    def run(obj, allowed):
        # obj: list of length ncol, maximize obj.x ; reduced costs row
        while True:
            # reduced cost r_j = obj_j - sum_i obj_{basis_i} T[i][j]
            cb = [obj[bi] for bi in basis]
            enter = None
            for j in range(ncol):
                if not allowed[j] or j in basis:
                    continue
                rj = obj[j] - sum(cb[i] * T[i][j] for i in range(m) if T[i][j])
                if rj > 0:
                    enter = j
                    break
            if enter is None:
                return
            leave = None
            best = None
            for i in range(m):
                if T[i][enter] > 0:
                    ratio = T[i][-1] / T[i][enter]
                    if best is None or ratio < best or (ratio == best and basis[i] < basis[leave]):
                        best, leave = ratio, i
            if leave is None:
                raise RuntimeError("unbounded")
            piv = T[leave][enter]
            T[leave] = [v / piv for v in T[leave]]
            for i in range(m):
                if i != leave and T[i][enter]:
                    f = T[i][enter]
                    T[i] = [vi - f * vl for vi, vl in zip(T[i], T[leave])]
            basis[leave] = enter

    allowed = [True] * ncol
    if art_cols:
        obj1 = [Fr(0)] * ncol
        for j in art_cols:
            obj1[j] = Fr(-1)
        run(obj1, allowed)
        if any(T[i][-1] != 0 for i in range(m) if basis[i] in art_cols):
            raise RuntimeError("infeasible")
        for j in art_cols:
            allowed[j] = False
        # drive remaining zero-level artificials out of the basis where possible
        for i in range(m):
            if basis[i] in art_cols:
                for j in range(ncol):
                    if allowed[j] and j not in basis and T[i][j] != 0:
                        piv = T[i][j]
                        T[i] = [v / piv for v in T[i]]
                        for k in range(m):
                            if k != i and T[k][j]:
                                f = T[k][j]
                                T[k] = [vk - f * vi for vk, vi in zip(T[k], T[i])]
                        basis[i] = j
                        break
    obj2 = [Fr(v) for v in c] + [Fr(0)] * (ncol - nvar)
    run(obj2, allowed)
    x = [Fr(0)] * nvar
    for i, bi in enumerate(basis):
        if bi < nvar:
            x[bi] = T[i][-1]
    return sum(ci * xi for ci, xi in zip(c, x)), x


# ---------------------------------------------------------------- games
class Game:
    def __init__(self, gens):
        self.n = len(gens[0])
        self.gens = [[Fr(v) for v in g] for g in gens]
        self.T = sum(self.gens[0])
        assert all(sum(g) == self.T for g in self.gens), "unequal totals"
        assert all(v >= 0 for g in self.gens for v in g), "negative entry"
        assert all(any(g[i] == 0 for g in self.gens) for i in range(self.n)), "not singleton-normalized"
        full = (1 << self.n) - 1
        sums = [[Fr(0)] * (1 << self.n) for _ in self.gens]
        for S in range(1, 1 << self.n):
            low = (S & -S).bit_length() - 1
            for k, g in enumerate(self.gens):
                sums[k][S] = sums[k][S & (S - 1)] + g[low]
        self.v = [min(s[S] for s in sums) for S in range(1 << self.n)]
        assert self.v[full] == self.T
        self.full = full

    def subset_sums(self, y):
        out = [Fr(0)] * (1 << self.n)
        for S in range(1, 1 << self.n):
            low = (S & -S).bit_length() - 1
            out[S] = out[S & (S - 1)] + y[low]
        return out

    def in_core(self, y):
        if sum(y) != self.T or any(v < 0 for v in y):
            return False
        s = self.subset_sums(y)
        return all(s[S] >= self.v[S] for S in range(1, self.full))

    def exact(self):
        """Every v(S) attained by a generator, and every generator in the core."""
        return all(self.in_core(g) for g in self.gens)


def solve(game, active, extra_rows, c, nvar):
    """max c.(y,t) over core rows (cutting planes) + extra rows."""
    n = game.n
    while True:
        rows = [([1] * n + [0] * (nvar - n), "=", game.T)]
        for S in active:
            rows.append(([1 if S >> i & 1 else 0 for i in range(n)] + [0] * (nvar - n), ">=", game.v[S]))
        rows += extra_rows
        val, x = simplex_max(c, rows, nvar)
        y = x[:n]
        s = game.subset_sums(y)
        worst, wS = Fr(0), None
        for S in range(1, game.full):
            d = game.v[S] - s[S]
            if d > worst:
                worst, wS = d, S
        if wS is None:
            return val, x
        active.add(wS)


def lex_selection(game, leximin):
    n = game.n
    nvar = n + 1  # y_0..y_{n-1}, t
    active = set(1 << i for i in range(n))
    fixed = {}
    stages = []
    while len(fixed) < n:
        free = [i for i in range(n) if i not in fixed]
        fix_rows = []
        for i, val in fixed.items():
            a = [0] * nvar
            a[i] = 1
            fix_rows.append((a, "=", val))
        tie = []
        for i in free:
            a = [0] * nvar
            a[i], a[n] = (1, -1) if leximin else (-1, 1)
            tie.append((a, ">=", 0))
        c = [0] * n + [1 if leximin else -1]
        val, _ = solve(game, active, fix_rows + tie, c, nvar)
        level = val if leximin else -val
        lev_rows = []
        for i in free:
            a = [0] * nvar
            a[i] = 1
            lev_rows.append((a, ">=" if leximin else "<=", level))
        newly = []
        for i in free:
            c = [0] * nvar
            c[i] = 1 if leximin else -1
            v2, _ = solve(game, active, fix_rows + lev_rows, c, nvar)
            if (v2 if leximin else -v2) == level:
                newly.append(i)
        assert newly, "no progress"
        for i in newly:
            fixed[i] = level
        stages.append([str(level), newly])
    y = [fixed[i] for i in range(n)]
    assert game.in_core(y)
    return y, stages, len(active)


# ---------------------------------------------------------------- families
def H(m):
    """Proposition 24(a); order W; b, c; d, e, e', g (generators X, P, Q, R)."""
    x = [1] * m + [3 * m, 5 * m] + [1, 1, 1, 1]
    B = [0] * m + [0, 0] + [4 * m + 1, 2 * m + 1, 2 * m + 1, m + 1]
    C = [0] * m + [3 * m + 2, 6 * m + 2] + [0, 0, 0, 0]
    D = [0] * m + [0, Fr(7 * m + 1, 2)] + [Fr(m + 1, 2), 2 * m + 1, 2 * m + 1, m + 1]
    return [x, B, C, D]


def H_claim(m):
    T = 9 * m + 4
    Lmin = [Fr(1)] * m + [Fr(3 * m), Fr(5 * m)] + [Fr(1)] * 4
    L = Fr(10 * m + 3, 5)
    Lmax = [Fr(1, 5 * m)] * m + [Fr(3, 5), L, L, L, L, Fr(5 * m + 4, 5)]
    return T, Lmin, Lmax, Fr(14 * (5 * m - 1), 5 * (9 * m + 4))


def K(m, r):
    """Proposition 24(b); order W; b, c, d; E; g (generators X, P, Q)."""
    y = m * (2 * r - 1)
    q = 2 * m + 1
    X = [1] * m + [m - 1, y] + [1] + [1] * r + [1]
    B0 = [0] * m + [0, 0] + [0] + [q] * r + [m + 1]
    C0 = [0] * m + [m + 1, r * q] + [0] + [0] * r + [0]
    return [X, B0, C0]


def K_claim(m, r):
    T = 2 * m * r + m + r + 1
    lam = Fr(2 * m + 1, m * (2 * r + 1))
    M = lam * m * (2 * r - 1)
    Lmin = [Fr(v) for v in K(m, r)[0]]
    Lmax = [lam] * m + [lam * (m - 1), M] + [lam] + [M] * r + [m + 1 - m * lam]
    return T, Lmin, Lmax, Fr(2 * (2 * m * r - m - 1), 2 * m * r + m + r + 1)


def G(p, k):
    g = [p * (k - 1)] + [1] * p + [0] * k
    h = [0] * (p + 1) + [p] * k
    return [g, h]


def G_claim(p, k):
    Lmin = [Fr(p * p * (k - 1), p + 1)] + [Fr(p, p + 1)] * (p + k)
    Lmax = [Fr(p * (k - 1), k)] + [Fr(1, k)] * p + [Fr(p * (k - 1), k)] * k
    return p * k, Lmin, Lmax, Fr(2 * (p * (k - 1) - 1), k * (p + 1))


def check(name, gens, claim):
    t0 = time.time()
    g = Game(gens)
    assert g.exact(), name + " not exact"
    T, cmin, cmax, crho = claim
    x, smin, a1 = lex_selection(g, True)
    z, smax, a2 = lex_selection(g, False)
    # the claims are stated for the printed scale; compare after scaling
    scale = g.T / T
    rho = sum(abs(a - b) for a, b in zip(x, z)) / g.T
    ok = (x == [v * scale for v in cmin] and z == [v * scale for v in cmax] and rho == crho)
    rec = {"game": name, "n": g.n, "T": str(g.T), "Lmin": [str(v) for v in x],
           "Lmax": [str(v) for v in z], "rho": str(rho), "rho_float": float(rho),
           "claimed_rho": str(crho), "matches_claim": ok,
           "leximin_stages": smin, "leximax_stages": smax,
           "active_rows": [a1, a2], "seconds": round(time.time() - t0, 1)}
    print(f"{name:10s} n={g.n:2d} rho={rho} ({float(rho):.4f}) claim={crho} {'OK' if ok else 'MISMATCH'} "
          f"[{rec['seconds']}s]", flush=True)
    return rec


def main():
    out = []
    for p, k in [(2, 3), (2, 4), (3, 3), (3, 4)]:
        out.append(check(f"G({p},{k})", G(p, k), G_claim(p, k)))
    for m in range(1, 9):  # n = 7..14
        out.append(check(f"v_{m}", H(m), H_claim(m)))
    # K_{m,r}: every (m,r) with n = m+r+4 <= 14, plus the n=14 best case
    for n in range(9, 15):
        for m in range(2, n - 6):
            r = n - 4 - m
            if r >= 3:
                out.append(check(f"w_{m},{r}", K(m, r), K_claim(m, r)))
    path = Path(__file__).resolve().parents[2] / "output" / "moderate_selectors.json"
    path.write_text(json.dumps(out, indent=1))
    bad = [r["game"] for r in out if not r["matches_claim"]]
    print("ALL MATCH" if not bad else f"MISMATCH: {bad}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
