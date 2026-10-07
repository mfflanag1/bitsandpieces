#!/usr/bin/env python3
"""Discovery only: find small dual certificates for the twelve-owner example.

For each objective c (a single source coordinate, A+B, or the source total) we
solve the core LP  max c.x  s.t.  x(K) >= v(K) for every nonempty coalition K,
x(N) = 196,  with SciPy/HiGHS, take the support of a basic dual solution, and
re-solve the dual equations on that support with exact fractions.  The exact
result is written to endpoint_certificates.json.  Nothing here is trusted: the
standard-library script check_endpoint_certificates.py re-verifies every
certificate exactly, and the Lean file re-verifies them in the kernel.

Usage: python3 -B find_endpoint_certificates.py > endpoint_certificates.json
Requires NumPy and SciPy (discovery only).
"""
from fractions import Fraction as F
import json

import numpy as np
from scipy.optimize import linprog

NAMES = ("P", "A", "G", "M", "B", "Q", "R", "D", "E", "F", "L", "N")
CAP = (2, 12, 46, 62, 75, 6, 10, 16, 22, 24, 56, 62)
T = 196
n = 12


def worth(mask):
    s = sum(CAP[i] for i in range(5) if mask >> i & 1)
    r = sum(CAP[i] for i in range(5, 12) if mask >> i & 1)
    return min(s, r)


MASKS = list(range(1, 1 << n))
VALUES = [worth(m) for m in MASKS]
OBJECTIVES = {
    "x_P": [0], "x_A": [1], "x_G": [2], "x_M": [3], "x_B": [4],
    "x_A+x_B": [1, 4], "sources": [0, 1, 2, 3, 4],
}


def exact_solve(columns, rhs):
    """Solve sum_k z_k columns[k] = rhs exactly (Gauss-Jordan; free vars = 0)."""
    rows = [[F(col[i]) for col in columns] + [F(rhs[i])] for i in range(len(rhs))]
    ncol = len(columns)
    piv_cols = []
    r = 0
    for c in range(ncol):
        p = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        inv = 1 / rows[r][c]
        rows[r] = [a * inv for a in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        piv_cols.append(c)
        r += 1
    for i in range(r, len(rows)):
        if rows[i][-1] != 0:
            raise ValueError("inconsistent support system")
    z = [F(0)] * ncol
    for i, c in enumerate(piv_cols):
        z[c] = rows[i][-1]
    return z


def certificate(targets):
    # Dual: min mu*T - sum lam_K v(K)  s.t.  mu - sum_{K ni i} lam_K = c_i,  lam >= 0.
    m = len(MASKS)
    cost = np.concatenate([[T], -np.array(VALUES, dtype=float)])
    A = np.zeros((n, m + 1))
    A[:, 0] = 1.0
    for k, mask in enumerate(MASKS):
        for i in range(n):
            if mask >> i & 1:
                A[i, k + 1] = -1.0
    b = np.array([1.0 if i in targets else 0.0 for i in range(n)])
    bounds = [(None, None)] + [(0, None)] * m
    res = linprog(cost, A_eq=A, b_eq=b, bounds=bounds, method="highs-ds")
    assert res.status == 0
    support = [k for k in range(m) if res.x[k + 1] > 1e-9]
    cols = [[1] * n] + [[-(MASKS[k] >> i & 1) for i in range(n)] for k in support]
    z = exact_solve(cols, [1 if i in targets else 0 for i in range(n)])
    mu, lam = z[0], z[1:]
    cert = [(MASKS[k], l) for k, l in zip(support, lam) if l != 0]
    bound = mu * T - sum(l * worth(mk) for mk, l in cert)
    return {"mu": str(mu), "bound": str(bound),
            "multipliers": [{"coalition": [NAMES[i] for i in range(n) if mk >> i & 1],
                             "mask": mk, "worth": worth(mk), "lambda": str(l)}
                            for mk, l in cert],
            "lp_value_float": res.fun}


out = {name: certificate(t) for name, t in OBJECTIVES.items()}
print(json.dumps({"names": NAMES, "capacities": CAP, "T": T, "certificates": out}, indent=1))
