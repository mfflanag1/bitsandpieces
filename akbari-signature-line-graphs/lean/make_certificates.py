#!/usr/bin/env python3
"""Regenerate the exact congruence certificates used in the Lean files GStar.lean and Examples.lean.

For each graph (an edge list), form the 0/1 adjacency matrix A of its line graph (two distinct
edges adjacent iff they share an endpoint), run exact rational symmetric elimination to get
P with P^T A P = diag(d), scale the columns of P to coprime integers, and (where requested) an
integer Q with Q P = P Q = k I. Every identity is re-checked here in integer arithmetic, and
again in Lean by kernel evaluation, so nothing printed here is trusted by the Lean proofs.

Usage: python3 make_certificates.py      (prints the Lean definitions to stdout)
Standard library only.
"""
from fractions import Fraction as Fr
from math import lcm, gcd
import sys, json

def line_adj(edges):
    m = len(edges)
    return [[1 if i != j and set(edges[i]) & set(edges[j]) else 0 for j in range(m)] for i in range(m)]

def congruence(A):
    n = len(A)
    C = [[Fr(x) for x in row] for row in A]
    T = [[Fr(int(i == j)) for j in range(n)] for i in range(n)]
    def colop(j, k, a):  # col_j += a col_k, row_j += a row_k ; T col_j += a T col_k
        for r in range(n): C[r][j] += a * C[r][k]
        for r in range(n): C[j][r] += a * C[k][r]
        for r in range(n): T[r][j] += a * T[r][k]
    remaining = list(range(n))
    while remaining:
        piv = next((k for k in remaining if C[k][k] != 0), None)
        if piv is None:
            pair = next(((i, j) for i in remaining for j in remaining if i != j and C[i][j] != 0), None)
            if pair is None: break
            i, j = pair
            colop(i, j, Fr(1))
            piv = i
        for j in remaining:
            if j != piv and C[piv][j] != 0:
                colop(j, piv, -C[piv][j] / C[piv][piv])
        remaining.remove(piv)
    for i in range(n):
        for j in range(n):
            if i != j: assert C[i][j] == 0
    return T, [C[i][i] for i in range(n)]

def inverse(M):
    n = len(M)
    a = [[Fr(x) for x in row] + [Fr(int(i == j)) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        p = next(r for r in range(c, n) if a[r][c] != 0)
        a[c], a[p] = a[p], a[c]
        pv = a[c][c]
        a[c] = [x / pv for x in a[c]]
        for r in range(n):
            if r != c and a[r][c] != 0:
                f = a[r][c]
                a[r] = [x - f * y for x, y in zip(a[r], a[c])]
    return [row[n:] for row in a]

def certificate(edges):
    A = line_adj(edges)
    n = len(A)
    T, d = congruence(A)
    # scale columns to integers
    for j in range(n):
        L = lcm(*[T[i][j].denominator for i in range(n)])
        g = gcd(*[T[i][j].numerator * (L // T[i][j].denominator) for i in range(n)])
        s = Fr(L, g)
        for i in range(n): T[i][j] *= s
        d[j] *= s * s
    P = [[int(x) for x in row] for row in T]
    # verify
    for i in range(n):
        for j in range(n):
            v = sum(P[k][i] * A[k][l] * P[l][j] for k in range(n) for l in range(n))
            assert v == (d[i] if i == j else 0)
    assert all(x.denominator == 1 for x in d)
    d = [int(x) for x in d]
    Qf = inverse(P)
    k = lcm(*[x.denominator for row in Qf for x in row])
    Q = [[int(x * k) for x in row] for row in Qf]
    for i in range(n):
        for j in range(n):
            assert sum(Q[i][l] * P[l][j] for l in range(n)) == (k if i == j else 0)
            assert sum(P[i][l] * Q[l][j] for l in range(n)) == (k if i == j else 0)
    return A, P, d, Q, k

from collections import deque
def mat(M):
    return "!![" + ";\n    ".join(", ".join(str(x) for x in row) for row in M) + "]"
def vec(v):
    return "![" + ", ".join(str(x) for x in v) + "]"
def bfs(n, edges):
    adj = {v: [] for v in range(n)}
    for a, b in edges: adj[a].append(b); adj[b].append(a)
    par = [0] * n; dep = [None] * n; dep[0] = 0
    q = deque([0])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if dep[w] is None: dep[w] = dep[u] + 1; par[w] = u; q.append(w)
    assert all(x is not None for x in dep)
    return par, dep
def emit(name, nverts, edges, with_q):
    A, P, d, Q, k = certificate(edges)
    m = len(edges)
    par, dep = bfs(nverts, edges)
    pos = sum(x > 0 for x in d); neg = sum(x < 0 for x in d); z = sum(x == 0 for x in d)
    out = [f"/-! ### `{name}`: {nverts} vertices, {m} edges; certificate inertia ({pos}, {z}, {neg}) -/", ""]
    out.append(f"/-- Edge list of `{name}`. -/")
    out.append(f"def {name}E : Fin {m} → Fin {nverts} × Fin {nverts} :=\n  " + vec([f"({a}, {b})" for a, b in edges]))
    out.append("")
    out.append(f"/-- BFS parent of each vertex (root `0`), a connectivity certificate. -/")
    out.append(f"def {name}Par : Fin {nverts} → Fin {nverts} := " + vec(par))
    out.append(f"/-- BFS depth of each vertex. -/")
    out.append(f"def {name}Depth : Fin {nverts} → ℕ := " + vec(dep))
    out.append("")
    out.append(f"/-- Congruence certificate `P` for the line graph of `{name}` (integer columns). -/")
    out.append(f"def {name}P : Matrix (Fin {m}) (Fin {m}) ℤ :=\n  " + mat(P))
    out.append("")
    out.append(f"/-- The diagonal of `Pᵀ A P`. -/")
    out.append(f"def {name}d : Fin {m} → ℤ := " + vec(d))
    if with_q:
        out.append("")
        out.append(f"/-- `Q` with `Q P = P Q = {k} • 1`, so `P` is invertible. -/")
        out.append(f"def {name}Q : Matrix (Fin {m}) (Fin {m}) ℤ :=\n  " + mat(Q))
        out.append(f"/-- The scalar `k` with `Q P = P Q = k • 1`. -/")
        out.append(f"def {name}k : ℤ := {k}")
    return "\n".join(out)

GRAPHS = [
    ("gstar", 14, [(0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (5, 6), (6, 7), (7, 8), (8, 4),
                   (9, 10), (10, 11), (11, 12), (12, 13), (13, 9), (0, 4), (1, 9)], False),
    ("cyc4", 4, [(0, 1), (1, 2), (2, 3), (3, 0)], True),
    ("cyc5", 5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], False),
    ("cyc6", 6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)], False),
    ("net", 6, [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4), (2, 5)], False),
    ("k33", 6, [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)], False),
]

if __name__ == "__main__":
    print("\n\n".join(emit(name, n, [list(e) for e in edges], q) for name, n, edges, q in GRAPHS))
