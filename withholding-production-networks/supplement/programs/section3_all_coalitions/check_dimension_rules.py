#!/usr/bin/env python3
"""Numerical sanity checks of the two all-coalition payment rules (Section 3).

NOT a proof.  Requires numpy.  Technologies: Leontief and random min-linear
F(C) = min_w w.C on d = 2, 3 resources.

Rules (per-resource amounts; owner i is paid sum_j (b_ij / C_j) * amount_j):
  uniform rule  A_j(C) = E F(C_j e_j + sum_{l != j} U_l C_l e_l), U_l iid Uniform[0,1]
  log rule      H_j(C) = E F(C_j e_j + U sum_{l != j} C_l e_l),   U with density
                c/(1-u) on (0, t0);  equivalently U = 1 - exp(-V/c), V Uniform[0,1].
A coalition holding aggregate a <= C is paid Y(a, C) = sum_j (a_j / C_j) amount_j(C).

Tests on random data (tolerances cover quadrature error):
  budget     sum_j A_j <= (k+1)/2 F(C),   sum_j H_j <= (1 + c (k-1)) F(C)
  coverage   Y(a, C) >= F(a)
  DP         Y(a, C) >= Y(a - w, C - w)            for 0 <= w <= a   (both rules)
  WP         Y(a, C) >= Y(a - w, C - w) + F(w)     (log rule)
Power check: the uniform rule must violate WP somewhere on Leontief d = 2
(its factor 3/2 is below 1 + c), and a violation is exhibited.
"""
import math, json, sys
import numpy as np

def solve_c():
    lo, hi = 0.5, 1.0
    for _ in range(200):
        mid = (lo + hi) / 2
        if mid * (2 - math.exp(-1 / mid)) < 1: lo = mid
        else: hi = mid
    return (lo + hi) / 2
c = solve_c(); t0 = 1 - math.exp(-1 / c)
assert abs(c * (1 + t0) - 1) < 1e-12 and abs(c - 0.5430633898) < 1e-9

NQ = 4000                               # midpoint nodes for 1-D integrals
V1 = (np.arange(NQ) + 0.5) / NQ
ULOG = 1 - np.exp(-V1 / c)              # nodes distributed as the log law
assert abs(ULOG.mean() - c) < 1e-6      # E U = c
NG = 300                                # per-dimension nodes for the uniform rule
G1 = (np.arange(NG) + 0.5) / NG

def make_F(W):
    W = np.asarray(W, float)
    return lambda X: (np.asarray(X, float) @ W.T).min(axis=-1)

def amounts_log(F, C):
    d = len(C); out = np.zeros(d)
    for j in range(d):
        if C[j] <= 0: continue
        X = np.outer(ULOG, C); X[:, j] = C[j]
        out[j] = F(X).mean()
    return out

def amounts_unif(F, C):
    d = len(C); out = np.zeros(d)
    act = [l for l in range(d) if C[l] > 0]
    for j in act:
        others = [l for l in act if l != j]
        if not others:
            out[j] = float(F(np.array([C]))[0]); continue
        grids = np.meshgrid(*([G1] * len(others)), indexing='ij')
        X = np.zeros((grids[0].size, d)); X[:, j] = C[j]
        for g, l in zip(grids, others): X[:, l] = g.ravel() * C[l]
        out[j] = F(X).mean()
    return out

def pay(am, a, C):
    return sum(a[j] / C[j] * am[j] for j in range(len(C)) if C[j] > 0)

rng = np.random.default_rng(20261109)
stats = dict(instances=0, budget=0, coverage=0, dp=0, wp=0)
worst = dict(unif_ratio=0.0, log_ratio=0.0, min_wp_slack=1e9, min_dp_slack=1e9, min_cov_slack=1e9)
TOL = 2e-3

def run(F, d, n_C=40, n_a=6):
    for _ in range(n_C):
        C = rng.uniform(0.05, 3.0, size=d) * rng.choice([1.0, 1.0, 10.0], size=d)
        if rng.random() < 0.15: C[rng.integers(d)] = 0.0        # a face of the orthant
        k = int((C > 0).sum()); FC = float(F(np.array([C]))[0])
        aU, aL = amounts_unif(F, C), amounts_log(F, C)
        stats['instances'] += 1
        assert aU.sum() <= (k + 1) / 2 * FC + TOL * (1 + FC), ('unif budget', C)
        assert aL.sum() <= (1 + c * (k - 1)) * FC + TOL * (1 + FC), ('log budget', C)
        stats['budget'] += 2
        if FC > 1e-9:
            worst['unif_ratio'] = max(worst['unif_ratio'], aU.sum() / FC)
            worst['log_ratio'] = max(worst['log_ratio'], aL.sum() / FC)
        for _ in range(n_a):
            a = C * rng.uniform(0, 1, size=d) * rng.choice([0.0, 1.0, 1.0], size=d)
            Fa = float(F(np.array([a]))[0])
            for am in (aU, aL):
                s = pay(am, a, C) - Fa
                worst['min_cov_slack'] = min(worst['min_cov_slack'], s)
                assert s >= -TOL * (1 + FC), ('coverage', C, a)
                stats['coverage'] += 1
            w = a * rng.uniform(0, 1, size=d) * rng.choice([0.0, 1.0, 1.0], size=d)
            if rng.random() < 0.2: w = a.copy()                 # withdraw everything
            C2, a2 = C - w, a - w
            Fw = float(F(np.array([w]))[0])
            bU, bL = amounts_unif(F, C2), amounts_log(F, C2)
            sdp = pay(aU, a, C) - pay(bU, a2, C2)
            assert sdp >= -TOL * (1 + FC), ('DP uniform', C, a, w)
            sdp2 = pay(aL, a, C) - pay(bL, a2, C2)
            assert sdp2 >= -TOL * (1 + FC), ('DP log', C, a, w)
            worst['min_dp_slack'] = min(worst['min_dp_slack'], sdp, sdp2); stats['dp'] += 2
            swp = pay(aL, a, C) - pay(bL, a2, C2) - Fw
            worst['min_wp_slack'] = min(worst['min_wp_slack'], swp)
            assert swp >= -TOL * (1 + FC), ('WP log', C, a, w, swp)
            stats['wp'] += 1

for d in (2, 3):
    run(make_F(np.eye(d)), d)                                    # Leontief
    for _ in range(6):                                           # random min-linear
        K = int(rng.integers(2, 6))
        W = rng.uniform(0, 1, size=(K, d)) * rng.choice([0.0, 1.0, 1.0], size=(K, d))
        W[W.sum(axis=1) == 0] = 1.0
        run(make_F(W), d, n_C=25)

# Extremes on Leontief d = 2: factor of the log rule tends to 1 + c on unbalanced
# aggregates; factor of the uniform rule tends to 3/2.
F2 = make_F(np.eye(2))
ext = {}
for ratio in (1, 2, 10, 100, 1000):
    C = np.array([1.0, float(ratio)])
    ext[ratio] = (amounts_unif(F2, C).sum(), amounts_log(F2, C).sum())
assert abs(ext[1000][0] - 1.5) < 5e-3 and abs(ext[1000][1] - (1 + c)) < 5e-3
assert abs(ext[1][1] - 2 * c) < 1e-3

# Power check: the uniform rule violates WP on Leontief d = 2.
viol = None
for B in (0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8):
    for h in (0.02, 0.05, 0.1, 0.2):
        Chi = np.array([1.0 + h, B + h]); ahi = np.array([h, B + h])   # coalition holds all of resource 2
        w = np.array([h, h]); Clo, alo = Chi - w, ahi - w
        s = pay(amounts_unif(F2, Chi), ahi, Chi) - pay(amounts_unif(F2, Clo), alo, Clo) - h
        if viol is None or s < viol[0]: viol = (s, B, h)
assert viol[0] < -1e-3, viol

out = dict(c=c, t0=t0, stats=stats, worst=worst, leontief_d2_totals_by_ratio={str(k): v for k, v in ext.items()},
           uniform_rule_WP_violation=dict(slack=viol[0], B=viol[1], h=viol[2]), tolerance=TOL, status='PASS')
print(json.dumps(out, indent=1))
if len(sys.argv) > 1: json.dump(out, open(sys.argv[1], 'w'), indent=1)
