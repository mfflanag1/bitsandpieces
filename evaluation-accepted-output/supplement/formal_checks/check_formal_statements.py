#!/usr/bin/env python3
"""Small exact or numerical checks of the formal statements in manuscript.tex.

These do not replace the proofs. They confirm that each statement, as written
in the paper, holds on explicit examples, and that the two worked
figures in Appendix C follow from the stated formulas.
"""
from __future__ import annotations

import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "repeated_runs"))
lines = []


def ok(label: str, cond: bool) -> None:
    lines.append(f"{'PASS' if cond else 'FAIL'}  {label}")
    if not cond:
        raise SystemExit("\n".join(lines))


# --- Proposition 5 (conditional-order reference distribution), by enumeration.
expected = {0: {3: Fraction(1)}, 4: {3: Fraction(1)},
            1: {1: Fraction(1, 2), 2: Fraction(1, 2)}, 3: {1: Fraction(1, 2), 2: Fraction(1, 2)},
            2: {0: Fraction(1, 3), 1: Fraction(1, 3), 2: Fraction(1, 3)}}
for s in range(5):
    seqs = [q for q in itertools.product((0, 1), repeat=4) if sum(q) == s]
    dist: dict[int, Fraction] = {}
    for q in seqs:
        adj = sum(q[j] == q[j + 1] for j in range(3))
        dist[adj] = dist.get(adj, Fraction(0)) + Fraction(1, len(seqs))
    ok(f"Proposition 5: distribution of Q given sum {s} is {dict(dist)}", dist == expected[s])

# The source implementation against brute force on single cells (mirrors the source unit test).
try:
    import pandas as pd
    from phase2_accepted_output import exact_order_test

    for s in range(5):
        pattern = [1] * s + [0] * (4 - s)
        panel = pd.DataFrame([{"cell_id": "c", "attempt_index": k + 1, "score_binarized": y}
                              for k, y in enumerate(pattern)])
        res = exact_order_test(panel)
        obs = sum(a == b for a, b in zip(pattern, pattern[1:]))
        ref = [sum(a == b for a, b in zip(p, p[1:])) for p in set(itertools.permutations(pattern))]
        ok(f"source exact_order_test equals brute force for sum {s}",
           abs(res["exact_upper_tail_p"] - sum(x >= obs for x in ref) / len(ref)) < 1e-12)
except ImportError as exc:  # sklearn missing in this interpreter
    lines.append(f"SKIP  source exact_order_test comparison ({exc})")

# --- Propositions 1-3, Lemma 1 on a random finite example (exact enumeration).
rng = np.random.default_rng(0)
n = 24
prob = rng.dirichlet(np.ones(n))
H = rng.uniform(1, 10, n)
Y = rng.integers(0, 2, n).astype(float)
C = rng.uniform(0, 6, n)
coarse = np.arange(n) % 3          # I1: 3 cells
fine = np.arange(n) % 6            # I2: 6 cells, refines I1


def delta(v: float, alpha: float) -> np.ndarray:
    return (Y + (1 - Y) * alpha) * H - C - v * H


def value(part: np.ndarray | None, d: np.ndarray) -> float:
    if part is None:
        return float(np.sum(prob * np.maximum(d, 0)))
    total = 0.0
    for g in np.unique(part):
        m = part == g
        total += max(float(np.sum(prob[m] * d[m])), 0.0)   # P(g) * (E[d | g])_+
    return total


d0 = delta(0.0, 0.0)
# Proposition 1: brute force over all policies measurable w.r.t. I1.
best = max(sum(a[g] * float(np.sum(prob[coarse == g] * d0[coarse == g])) for g in range(3))
           for a in itertools.product((0, 1), repeat=3))
ok("Proposition 1: sup over I1-measurable policies equals E[(E[Delta|I1])_+]", abs(best - value(coarse, d0)) < 1e-12)
ok("Proposition 2: V(I1) <= V(I2) <= E[Delta_+]", value(coarse, d0) <= value(fine, d0) + 1e-12 <= value(None, d0) + 2e-12)
grid_v = np.linspace(0.05, 0.30, 26)
grid_a = np.linspace(0.0, 0.5, 26)
vals = np.array([[value(fine, delta(v, a)) for a in grid_a] for v in grid_v])
ok("Proposition 3: V is smallest at (v_max, alpha_min) and largest at (v_min, alpha_max) on the grid",
   abs(vals.min() - vals[-1, 0]) < 1e-12 and abs(vals.max() - vals[0, -1]) < 1e-12)
ok("Proposition 3: V is weakly decreasing in v and weakly increasing in alpha on the grid",
   bool(np.all(np.diff(vals, axis=0) <= 1e-12) and np.all(np.diff(vals, axis=1) >= -1e-12)))
# Lemma 1 (regret) for every I2-measurable policy.
cond = {g: float(np.sum(prob[fine == g] * d0[fine == g])) for g in range(6)}   # P(g) * m(g)
worst = 0.0
for a in itertools.product((0, 1), repeat=6):
    lhs = value(fine, d0) - sum(a[g] * cond[g] for g in range(6))
    rhs = sum(abs(cond[g]) for g in range(6) if a[g] != (cond[g] >= 0))
    worst = max(worst, abs(lhs - rhs))
ok("Lemma 1: regret identity for all 64 I2-measurable policies", worst < 1e-12)

# --- Proposition 4 and Corollary 2 by finite differences.
# Example: Z ~ Exp(1), g(z) = z / (1 + z). Then A(lam) = exp(-lam) and
# M(lam) = E[p 1{Z >= lam}] = exp(-lam) - e * E1(1 + lam), with E1 the exponential integral.
from scipy.special import exp1

A = lambda x: float(np.exp(-x))
M = lambda x: float(np.exp(-x) - np.e * exp1(1 + x))
mu = lambda x: M(x) / A(x)
lam, h = 0.8, 1e-5
num = (mu(lam + h) - mu(lam - h)) / (2 * h)
formula = np.exp(-lam) / A(lam) * (mu(lam) - lam / (1 + lam))
ok(f"Proposition 4: finite difference {num:.6f} vs formula {formula:.6f}", abs(num - formula) < 1e-6)
ok("Proposition 4: g increasing, so mu'(lam) >= 0", formula >= 0)
numk = (M(lam + h) - M(lam - h)) / (2 * h)
ok(f"Corollary 2: finite difference {numk:.6f} vs -g f = {-(lam / (1 + lam)) * np.exp(-lam):.6f}",
   abs(numk + (lam / (1 + lam)) * np.exp(-lam)) < 1e-6)

# --- Corollary 3 and Lemma 3 at the GPT-5 figures quoted in Appendix C.
support = HERE.parent / "selection" / "support" / "marginal_entrant_bounds.json"
e = json.loads(support.read_text())
A0, A1, mu0, mu1 = e["before_adoption"], e["after_adoption"], e["before_selected_success"], e["after_selected_success"]
pE = (A1 * mu1 - A0 * mu0) / (A1 - A0)
ok(f"Corollary 3: entrant success {pE:.4f} (manuscript: 67.5%)", abs(pE - 0.6753) < 5e-4)
ok("Corollary 3: mu1 - mu0 = (A1 - A0)(pE - mu0)/A1", abs((mu1 - mu0) - (A1 - A0) * (pE - mu0) / A1) < 1e-12)
eps, dlt = 0.10, 0.05
xbar = min(eps, A0, 1 - A1)
dT, dA = A1 * mu1 - A0 * mu0, A1 - A0
U = lambda x: min(1.0, max(0.0, (dT + dlt * (A0 - x) + x) / (dA + x)))
upper = max(U(0.0), U(xbar))
ok(f"Lemma 3: entrant upper bound {upper:.4f} (manuscript: 81.6%)", abs(upper - 0.8157) < 5e-4)
# Lemma 3 by direct search over feasible (x, s, r).
best_hi = 0.0
for x in np.linspace(0, xbar, 201):
    hi = (dT + x + dlt * (A0 - x)) / (dA + x)
    best_hi = max(best_hi, min(1.0, hi))
ok("Lemma 3: grid search over exit mass gives the same upper bound", abs(best_hi - upper) < 1e-9)

# --- Lemma 2 at the pooled panel moments quoted in Appendix B.
p, rho, k = 0.6619433198380567, 0.8218529382859449, 4
es2 = k * p + k * (k - 1) * (p * p + rho * p * (1 - p))
ok(f"Lemma 2: exchangeable form gives lower bound {(k * p) ** 2 / es2:.4f} <= observed 0.7294",
   (k * p) ** 2 / es2 <= 0.7294197031039136)
curve = (HERE.parent / "repeated_runs" / "outputs" / "phase2_retry_curve_v1_1.csv").read_text().splitlines()
hdr = curve[0].split(",")
row4 = dict(zip(hdr, curve[4].split(",")))
ok(f"Lemma 2: empirical-moment bound in the re-run output is {float(row4['paley_zygmund_union_lower_bound']):.4f} (manuscript: 68.72%)",
   abs(float(row4["paley_zygmund_union_lower_bound"]) - 0.6872) < 5e-5)

# --- Arithmetic statements derived from source numbers.
U4, p1 = 0.7294197031039136, 0.6619433198380567
ok(f"share of first-run failures with no success in the next three = {(1 - U4) / (1 - p1):.4f} (manuscript: 80%)",
   abs((1 - U4) / (1 - p1) - 0.80) < 0.005)
ok("second run: pooled rate implies 22.4 points", abs((1 - (1 - p1) ** 2 - p1) * 100 - 22.4) < 0.05)
ok("gap between success-conditioned and attempt-every-task ratios: 9.8 and 8.5 points",
   abs((1.0804529142 - 0.9822204331) * 100 - 9.8) < 0.05 and abs((0.9890481189 - 0.9039621101) * 100 - 8.5) < 0.05)

print("\n".join(lines))
(HERE / "FORMAL_STATEMENTS_OUTPUT.txt").write_text("\n".join(lines) + "\n")
