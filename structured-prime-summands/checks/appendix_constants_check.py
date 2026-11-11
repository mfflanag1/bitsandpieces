#!/usr/bin/env python3
"""Exact check of the numerical inequalities used in Appendix A (Lemmas A.6, A.7, A.8, A.10 and Appendix C).

Each line reproduces one arithmetic step of the paper with Fractions. It checks
arithmetic only, not the analytic argument around it.
"""
from fractions import Fraction as F

checks = []

def check(name, ok):
    checks.append((name, ok))
    print(("PASS " if ok else "FAIL ") + name)

# Case 1: delta = 1/(2B): 4/(sigma-beta) <= (3/delta + B) a = 7 B a, and 1-beta >= 4/(7Ba) - 1/(2Ba) = 1/(14Ba)
check("case1: 3/delta + B = 7B with delta=1/(2B)", 3 * 2 + 1 == 7)
check("case1: 4/7 - 1/2 = 1/14", F(4, 7) - F(1, 2) == F(1, 14))
# Case 2: g = 1/(20Ba), u = delta/a, delta = 1/(100B): u/(4g^2) = 100 B^2 a^2 u = B a
check("case2: (1/(100B)) * 100 B^2 = B", F(1, 100) * 100 == 1)
check("case2: 3/delta + 2B = 302B", 3 * 100 + 2 == 302)
check("case2: 4/302 - 1/100 > 1/310", F(4, 302) - F(1, 100) > F(1, 310))
# Case 3 and two-real-zeros: lambda = 1/(2B), eps = 1/10
eps = F(1, 10)
lhs = 1 + F(1, 2)                     # 1/u + B a = (1 + 1/2) a/lambda
rhs = 2 * (1 + eps) / ((1 + eps) ** 2 + eps ** 2)
check("case3: 2(1+e)/((1+e)^2+e^2) > 1.80", rhs > F(180, 100))
check("case3: 1.5 < 1.80 (contradiction)", lhs < F(180, 100))
check("two real zeros: 1.5 - 2/(1+eps) < 0", lhs - 2 / (1 + eps) < 0)
check("g = eps*lambda = 1/(20B)", eps * F(1, 2) == F(1, 20))
check("c0 = 1/(310B) is the smallest of 1/(14B), 1/(310B), 1/(20B)",
      min(F(1, 14), F(1, 310), F(1, 20)) == F(1, 310))
# Landau--Page: same numbers with B'
check("page: 1.5 - 2/1.1 < 0", F(3, 2) - 2 / F(11, 10) < 0)
# Estermann: x = 2 - sigma <= 9/8 so (2/3) x <= 3/4; tail sum_{m>=m0} (3/4)^m <= 4 (3/4)^m0
check("estermann: (2/3)(9/8) = 3/4", F(2, 3) * F(9, 8) == F(3, 4))
check("estermann: sum_{m>=0} (3/4)^m = 4", 1 / (1 - F(3, 4)) == 4)
# Appendix C: Markov bounds
check("C: 1 - (1/25)/(1/16) = 9/25 >= 1/3", 1 - F(1, 25) / F(1, 16) >= F(1, 3))
check("C: 1 - 0.004/0.12 >= 1/2", 1 - F(4, 1000) / F(12, 100) >= F(1, 2))

bad = [n for n, ok in checks if not ok]
print(f"{len(checks)} checks, {len(bad)} failures")
raise SystemExit(1 if bad else 0)
