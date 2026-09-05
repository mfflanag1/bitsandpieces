"""Large-core check for two five-player games of the paper.

A balanced game v has a large core if every y with y(S) >= v(S) for all S
satisfies y >= x for some core allocation x.  The set
D = {y : y(S) >= v(S) for all coalitions S} equals conv(vertices of D) + R^N_+,
so it suffices to test the vertices.  Vertices are enumerated in exact
rational arithmetic (every n-subset of coalitions with a nonsingular system,
kept if the solution lies in D); for each vertex y, exact linear arithmetic
(z3) decides whether some core allocation x satisfies x <= y.

Games (lower envelopes of the listed allocations):
  Example 2.7, and Proposition 6.1 with m = 4 (players 1..4, r).
Run from the package root:  python3 independent_check/check_large_core.py
"""
import itertools
from fractions import Fraction as F
import z3


def envelope(G):
    n = len(G[0])
    return n, {S: min(sum(g[i] for i in range(n) if S >> i & 1) for g in G)
               for S in range(1, 1 << n)}


def solve(rows, rhs):
    n = len(rows)
    A = [[F(x) for x in r] + [F(b)] for r, b in zip(rows, rhs)]
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return None
        A[c], A[p] = A[p], A[c]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c] / A[c][c]
                A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return tuple(A[i][n] / A[i][i] for i in range(n))


def check(name, G):
    n, v = envelope(G)
    full = (1 << n) - 1
    coalitions = list(v)
    verts = set()
    for comb in itertools.combinations(coalitions, n):
        y = solve([[S >> i & 1 for i in range(n)] for S in comb], [v[S] for S in comb])
        if y is not None and all(sum(y[i] for i in range(n) if S >> i & 1) >= v[S]
                                 for S in coalitions):
            verts.add(y)
    undominated = []
    for y in sorted(verts):
        x = [z3.Real("x%d" % i) for i in range(n)]
        s = z3.Solver()
        s.add(z3.Sum(x) == v[full])
        for S in coalitions:
            s.add(z3.Sum([x[i] for i in range(n) if S >> i & 1]) >= v[S])
        for i in range(n):
            s.add(x[i] <= z3.RealVal(str(y[i])))
        if s.check() != z3.sat:
            undominated.append(y)
    print("%s: %d vertices of D; vertices with no core allocation below them: %d"
          % (name, len(verts), len(undominated)))
    print("  large core:", "YES" if not undominated else "NO")
    return not undominated


ok = check("Example 2.7", [[2, 0, 3, 5, 0], [0, 2, 1, 4, 3], [0, 0, 0, 0, 10], [1, 1, 2, 3, 3]])
m = 4  # Proposition 6.1, coordinates (1, 2, 3, 4, r)
ok &= check("Proposition 6.1, m = 4", [[0, 0, 0, m - 1, m - 1], [0, 0, m - 1, m - 1, 0],
                                        [1, 1, 1, 0, m - 1], [1, 1, 1, 1, m - 2]])
print("OVERALL:", "PASS" if ok else "FAIL")
raise SystemExit(0 if ok else 1)
