"""Independent re-derivation of the finite rigidity data (Theorem 7.1 and the two dyadic centres).

Reviewer script (2026-11-25).  Reads no other file; the row data are retyped from the Lean
sources (DyadicGraph.lean: graphRows8388608, graphRows16777216; EightRowCerts.lean: rows_N).

For each centre it recomputes, from the integers alone:
  * the factorization of every row t, the shell N/4 <= t <= N/2 and primality of N - t;
  * the divisors d of t with d*d <= N;
  * the band / mark tests in integer form (s^6 > N, s^1000 <= N^203, q^1000 > N^203, q^20 < N^9);
  * the exact value of  min over real c with c_1 = 1 of  max_t |K(t)|  (K(t) = sum of c_d over
    the divisors d of t with d*d <= N), by an exact rational LP solved through its dual:
    a rational combination  sum_t y_t K(t) = c_1  (identity of linear forms) gives
    max|K| >= 1/||y||_1, and an explicit rational c attaining 1/||y||_1 proves optimality.
The LP is solved in floating point (scipy/HiGHS) only to GUESS y and c; both are then
rationalized and verified exactly with Fractions.

Run: python3 -I -B check_rows_sharp.py   (needs numpy and scipy)
"""
from fractions import Fraction
from math import isqrt

CENTRES = {
    142590: [65231, 36311, 41921, 46453, 48719, 39589, 66847, 69113],
    143010: [71299, 35783, 41921, 46453, 53251, 39589, 66847, 69113],
    148470: [71299, 37279, 39479, 43747, 50149, 39589, 62953, 65087],
    2 ** 23: [2099959, 2105599, 2097439, 2503297, 3211099, 2153191, 2149051, 2215951, 3248887,
              3970069, 3725329, 3387217],
    2 ** 24: [4195379, 4201607, 5331563, 5535317, 4292957, 4428329, 7458713, 4363427, 7544753,
              7903079, 6902969, 4580789],
}


def is_prime(n):
    return n >= 2 and all(n % q for q in range(2, isqrt(n) + 1))


def factor(n):
    out, q = [], 2
    while q * q <= n:
        while n % q == 0:
            out.append(q)
            n //= q
        q += 1
    if n > 1:
        out.append(n)
    return out


def small_divisors(N, t):
    return [d for d in range(1, isqrt(N) + 2) if t % d == 0 and d * d <= N]


def classify(N, fs):
    band = lambda s: s ** 6 > N and s ** 1000 <= N ** 203
    marked = lambda q: q ** 1000 > N ** 203 and q ** 20 < N ** 9      # sufficient for q <= D(N), N >= 10^5
    if len(fs) == 2 and band(fs[0]) and fs[1] ** 2 > N:
        return "B"
    if len(fs) == 3 and band(fs[0]) and marked(fs[1]) and marked(fs[2]):
        return "A3"
    if len(fs) == 3 and all(map(marked, fs)):
        return "H"
    return "?"


def exact_minimax(N, rows):
    """Return (value, y, c) with value = min_{c_1=1} max_t |K(t)| certified exactly."""
    import numpy as np
    from scipy.optimize import linprog

    divs = [small_divisors(N, t) for t in rows]
    labels = sorted({d for ds in divs for d in ds})
    assert labels[0] == 1
    m, n = len(rows), len(labels)
    A = np.zeros((m, n))
    for i, ds in enumerate(divs):
        for d in ds:
            A[i, labels.index(d)] = 1.0
    # dual LP: minimize ||y||_1 subject to A^T y = e_1.   y = yp - ym, yp, ym >= 0.
    cost = np.ones(2 * m)
    Aeq = np.hstack([A.T, -A.T])
    beq = np.zeros(n)
    beq[0] = 1.0
    res = linprog(cost, A_eq=Aeq, b_eq=beq, bounds=[(0, None)] * (2 * m), method="highs")
    assert res.status == 0, res.message
    y = [Fraction(float(res.x[i] - res.x[m + i])).limit_denominator(1000) for i in range(m)]
    # exact check of the identity  sum_t y_t K(t) = c_1
    comb = {d: Fraction(0) for d in labels}
    for yi, ds in zip(y, divs):
        for d in ds:
            comb[d] += yi
    assert comb[1] == 1 and all(v == 0 for d, v in comb.items() if d != 1), comb
    norm1 = sum(abs(v) for v in y)
    value = 1 / norm1
    # primal LP: minimize eps subject to |K(t)| <= eps, c_1 = 1  (variables: c_d for d != 1, eps)
    cobj = np.zeros(n)            # variables: c_{labels[1:]}, eps
    cobj[-1] = 1.0
    Aub, bub = [], []
    for i in range(m):
        row = np.zeros(n)
        for d in divs[i]:
            if d != 1:
                row[labels.index(d) - 1] = 1.0
        up = row.copy(); up[-1] = -1.0          #  K - 1*... :  sum c_d - eps <= -1
        lo = -row.copy(); lo[-1] = -1.0         # -sum c_d - eps <=  1
        Aub += [up, lo]
        bub += [-1.0, 1.0]
    res2 = linprog(cobj, A_ub=np.array(Aub), b_ub=np.array(bub),
                   bounds=[(None, None)] * (n - 1) + [(0, None)], method="highs")
    assert res2.status == 0, res2.message
    c = {1: Fraction(1)}
    for j, d in enumerate(labels[1:]):
        c[d] = Fraction(float(res2.x[j])).limit_denominator(1000)
    vals = [sum(c[d] for d in ds) for ds in divs]
    assert max(abs(v) for v in vals) == value, (max(abs(v) for v in vals), value)
    return value, y, c, vals


def main():
    for N, rows in CENTRES.items():
        print(f"N = {N}  (isqrt = {isqrt(N)})")
        assert N % 2 == 0 and N >= 100000
        kinds = []
        for t in rows:
            fs = factor(t)
            assert len(set(fs)) == len(fs)
            assert N <= 4 * t and 2 * t <= N and is_prime(N - t), (N, t)
            ds = small_divisors(N, t)
            assert ds == sorted([1] + [p for p in fs if p * p <= N]), (N, t, ds)
            kind = classify(N, fs)
            assert kind != "?", (N, t, fs)
            kinds.append(kind)
            print(f"   t = {t:8d} = {' * '.join(map(str, fs)):<18} class {kind:2}  N - t = {N - t} prime"
                  f"   divisors d, d*d <= N: {ds}")
        print(f"   classes: B={kinds.count('B')}, A3={kinds.count('A3')}, H={kinds.count('H')}")
        value, y, c, vals = exact_minimax(N, rows)
        print(f"   exact  min over c (c_1 = 1) of max_t |K(t)|  =  {value}")
        print(f"   dual multipliers y_t (sum_t y_t K(t) = c_1 identically; ||y||_1 = {1 / value}):")
        print("      " + ", ".join(str(v) for v in y))
        print("   extremal coefficients: " + ", ".join(f"c_{d} = {v}" for d, v in sorted(c.items())))
        print("   row values at the extremal point: " + ", ".join(str(v) for v in vals))
        print()


if __name__ == "__main__":
    main()
