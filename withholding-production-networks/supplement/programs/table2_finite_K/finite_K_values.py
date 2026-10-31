#!/usr/bin/env python3
"""Evaluate the explicit single-owner bounds at finite K.

Upper bound (source: P8 manuscript.tex, Theorem "General sharp-order upper bound",
eq. (prod:constant)):
    C_j(K) = j + (log K + 2 log j + 1) / alpha_j,  alpha_j = log(j^3 / (j^2 + j - 1)),
for every integer j >= 2.  We report min over j, the minimising j, the value at the
theorem's own asymptotic choice j = max{2, ceil(L / log(2+L)^2)}, L = log K, and
log K / log log K.

Lower bound (source: P8 supplement.tex, Lemma "Weighted-profile hierarchy",
eq. (eq:weighted-bound), at the parameters of Theorem "Owner-count range",
eq. (ext:eq:owner-lower-finite)):  for hierarchy height h >= 2,
    ell = ceil(log(h+1)), g = ceil(sqrt(ell)), m = h g, alpha = 1/g,
    A = (h+1) m - h^2, lambda = A g, Z = sum_{r<=h} lambda^r / r!,
    k_h = ceil(2 ell Z),  p_r = lambda^r / (r! Z),
    lemma bound     = A / ((1+alpha) * Tcal),
                      Tcal = m + (m-1) sum_{r=1}^h (sum_{t>=r} p_t)^k,
    displayed bound = (h+1-h/g) / ((1+1/g)(1+h/(h+1)^2)).
The number of pools k_h is the number of linear forms K of the Leontief technology
and its number of resources d; the number of owners is k_h * m.
Exact rational arithmetic is used for A, lambda, Z, k_h; Tcal is evaluated in
high-precision decimal.  Standard library only.
"""
import math, json, sys
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
getcontext().prec = 600

def C(j, K):
    a = math.log(j**3 / (j*j + j - 1))
    return j + (math.log(K) + 2*math.log(j) + 1) / a

def upper_row(K):
    L = math.log(K)
    best = min(range(2, 2000), key=lambda j: C(j, K))
    jthm = max(2, math.ceil(L / math.log(2 + L)**2))
    ratio = L / math.log(L) if L > 1 else None  # log log K <= 0 for K <= e
    return dict(K=K, logK=L, j_best=best, C_best=C(best, K), j_theorem=jthm,
                C_theorem=C(jthm, K), logK_over_loglogK=ratio,
                C_best_over_rate=(C(best, K)/ratio if ratio else None))

def lower_row(h):
    ell = math.ceil(math.log(h + 1)); g = math.ceil(math.sqrt(ell)); m = h*g
    assert m > h
    A = (h + 1)*m - h*h
    lam = F(A*g)
    terms = [lam**r / math.factorial(r) for r in range(h + 1)]
    Z = sum(terms)
    k = math.ceil(2*ell*Z)
    Zd = D(Z.numerator)/D(Z.denominator)
    p = [D(t.numerator)/D(t.denominator)/Zd for t in terms]
    heads = [sum(p[:r], D(0)) for r in range(h + 1)]          # P(type < r)
    # (1 - head)^k computed as exp(k * ln(1 - head)) at 600 digits
    Tcal = D(m) + D(m - 1)*sum(((D(1) - heads[r]).ln()*D(k)).exp() for r in range(1, h + 1))
    bound = D(A)/((D(1) + D(1)/D(g))*Tcal)
    assert Tcal <= D(m)*(D(1) + D(h)*(-(D(k)*p[0])).exp()) * (D(1) + D(10)**-50)
    displayed = float((h + 1 - F(h, g)) / ((1 + F(1, g))*(1 + F(h, (h + 1)**2))))
    assert float(bound) >= displayed - 1e-12, (h, float(bound), displayed)
    up = upper_row(float(k)) if k < 10**300 else dict(C_best=float('nan'), j_best=0, logK_over_loglogK=float('nan'))
    return dict(h=h, ell=ell, g=g, m=m, A=A, k_h=str(k), log10_k_h=float(D(k).log10()),
                log_k_h=float(D(k).ln()), owners=str(k*m), lemma_bound=float(bound),
                displayed_bound=displayed, upper_C_best_at_K_equal_k_h=up['C_best'],
                j_best=up['j_best'], logK_over_loglogK_at_k_h=up['logK_over_loglogK'])

Ks = [2, 3, 4, 10, 100, 10**3, 10**4, 10**6, 10**9, 10**12, 10**24, 10**50, 10**100]
out = dict(upper=[upper_row(K) for K in Ks], lower=[lower_row(h) for h in range(2, 47)])
print("UPPER BOUND  min_j C_j(K)  versus  log K / log log K")
print(f"{'K':>8} {'j*':>4} {'min_j C_j(K)':>13} {'j_thm':>6} {'C_{j_thm}(K)':>13} {'logK/loglogK':>13} {'ratio':>7}")
for r in out['upper']:
    rate = r['logK_over_loglogK']
    print(f"{r['K']:>8.0e} {r['j_best']:>4d} {r['C_best']:>13.3f} {r['j_theorem']:>6d} {r['C_theorem']:>13.3f} "
          + (f"{rate:>13.3f} {r['C_best_over_rate']:>7.2f}" if rate else f"{'n/a':>13} {'n/a':>7}"))
print()
print("LOWER BOUND certificate (weighted-profile hierarchy) at the parameters of the owner-count theorem")
print(f"{'h':>2} {'ell':>3} {'g':>2} {'m':>3} {'k_h':>14} {'log10 k_h':>10} {'lemma bound':>12} {'displayed':>10} {'min_j kappa_j(k_h)':>19} {'logK/loglogK':>13}")
for r in out['lower']:
    kk = r['k_h'] if len(r['k_h']) <= 12 else f"{float(r['k_h']):.3e}"
    print(f"{r['h']:>2d} {r['ell']:>3d} {r['g']:>2d} {r['m']:>3d} {kk:>14} {r['log10_k_h']:>10.2f} {r['lemma_bound']:>12.4f} {r['displayed_bound']:>10.4f} "
          f"{r['upper_C_best_at_K_equal_k_h']:>19.3f} {r['logK_over_loglogK_at_k_h']:>13.3f}")

# Table 2 of the manuscript: for round K, the largest certificate with k_h <= K
# (beta_prod(K) is nondecreasing in K because it is a supremum over technologies
# with AT MOST K forms), the upper bound min{K, min_j kappa_j(K)} (the term K is the
# grand-marginal bound), and log K / log log K.
print()
print("TABLE 2 ROWS")
print(f"{'K':>8} {'cert. lower':>12} {'(h, k_h)':>22} {'min_j kappa_j':>14} {'j*':>3} {'min{K,.}':>9} {'logK/loglogK':>13}")
table = []
for r in out['upper']:
    K = r['K']
    best = None
    for lr in out['lower']:
        if int(lr['k_h']) <= K and (best is None or lr['lemma_bound'] > best['lemma_bound']):
            best = lr
    low = best['lemma_bound'] if best else 1.0
    tag = f"h={best['h']}, k_h={float(best['k_h']):.3g}" if best else "none"
    row = dict(K=K, certified_lower=low, certificate=tag, kappa_best=r['C_best'], j_best=r['j_best'],
               upper=min(K, r['C_best']), rate=r['logK_over_loglogK'])
    table.append(row)
    rate = f"{row['rate']:>13.2f}" if row['rate'] and K > 3 else f"{'--':>13}"
    print(f"{K:>8.0e} {low:>12.2f} {tag:>22} {row['kappa_best']:>14.2f} {row['j_best']:>3d} {row['upper']:>9.2f} {rate}")
out['table2'] = table
json.dump(out, open(sys.argv[1], 'w'), indent=1)
