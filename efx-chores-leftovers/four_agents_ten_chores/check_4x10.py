"""Exhaustive check of the 4-agent, 10-chore instance (costs <= 12).

Enumerates all 4^10 = 1,048,576 labelled allocations and reports
  * the number of exact EFX allocations,
  * the optimal EFX approximation factor (min over allocations of the worst
    ratio c_i(X_i minus e) / c_i(X_j)), computed exactly with fractions,
  * how many labelled allocations attain it.

Conventions: chores, positive costs. An allocation is alpha-EFX if for all
i != j and every chore e in X_i: c_i(X_i) - c_i(e) <= alpha * c_i(X_j).
Empty own bundles impose nothing; 0/0 counts as ratio 0, x/0 (x>0) as infinity.

Usage: python3 check_4x10.py [instance.json]
"""
import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np


def main():
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("instance.json")
    C = np.array(json.loads(path.read_text())["costs"], dtype=np.int64)
    n, m = C.shape
    owners = np.array(list(itertools.product(range(n), repeat=m)), dtype=np.int8)  # N x m
    N = owners.shape[0]
    onehot = owners[:, :, None] == np.arange(n)[None, None, :]  # N x m x n (chore g held by j)
    # S[a, i, j] = cost to agent i of bundle j
    S = np.einsum("ig,agj->aij", C, onehot.astype(np.int64))
    # worst ratio as a fraction num/den; start at 0/1
    num = np.zeros(N, dtype=np.int64)
    den = np.ones(N, dtype=np.int64)
    inf = np.zeros(N, dtype=bool)
    for i in range(n):
        for g in range(m):
            held = owners[:, g] == i
            r = S[:, i, i] - C[i, g]  # residual after removing g from own bundle
            for j in range(n):
                if j == i:
                    continue
                s = S[:, i, j]
                # ratio r/s; infinite if s == 0 and r > 0; zero if r == 0
                is_inf = held & (s == 0) & (r > 0)
                inf |= is_inf
                bigger = held & (s > 0) & (r * den > num * s)
                num = np.where(bigger, r, num)
                den = np.where(bigger, s, den)
    efx = (~inf) & (num <= den)
    finite = ~inf
    pairs = np.unique(np.stack([num[finite], den[finite]], axis=1), axis=0)
    best = min(Fraction(int(a), int(b)) for a, b in pairs)
    attain = finite & (num * best.denominator == den * best.numerator)
    first = owners[attain][0].tolist()
    out = {
        "instance": path.name,
        "agents": n,
        "chores": m,
        "labelled_allocations": int(N),
        "exact_efx_allocations": int(efx.sum()),
        "optimal_factor": str(best),
        "allocations_attaining_optimum": int(attain.sum()),
        "first_attaining_owner_list": first,
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
