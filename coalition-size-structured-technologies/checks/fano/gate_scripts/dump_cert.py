"""Dump the exact rational dual certificate (support rows) for one (class, s, contract) case."""
import sys, json
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
import fano_lp as f

cls, s, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3] == "out"
reps, var, rows = f.build(cls, s, out)
inv = {j: k for k, j in var.items()}
nv = len(var) + 1
A = lil_matrix((len(rows), nv)); b = np.zeros(len(rows))
for k, (d, rhs) in enumerate(rows):
    for j, c in d.items():
        A[k, j] = -float(c)
    b[k] = -float(rhs)
c = np.zeros(nv); c[0] = 1
res = linprog(c, A_ub=A.tocsr(), b_ub=b, bounds=(0, None), method="highs")
lam = [max(Fr(0), Fr(-m).limit_denominator(10**6)) for m in res.ineqlin.marginals]
col = [Fr(0)] * nv
for (d, rhs), l in zip(rows, lam):
    for j, cc in d.items():
        col[j] += l * cc
assert all(col[j] <= (1 if j == 0 else 0) for j in range(nv))
lower = sum(l * rhs for (d, rhs), l in zip(rows, lam))
print("certified lower bound:", lower, " support rows:", sum(1 for l in lam if l))
def name(j):
    if j == 0: return "kappa"
    own, others = inv[j]
    return f"y[{own:07b}|{','.join(format(o,'07b') for o in others)}]"
for (d, rhs), l in zip(rows, lam):
    if l:
        print(f"{l} * ( " + " + ".join(f"{cc}*{name(j)}" for j, cc in sorted(d.items())) + f" >= {rhs} )")
