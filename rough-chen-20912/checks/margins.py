# Exact-rational re-check of the level/margin arithmetic (LEAN_TARGETS A4-A10).
# Standard library only. No project module is imported.
from fractions import Fraction as F


def L(v):
    return min((9 + 5 * v) / 22, (9 - 5 * v) / 12)


def margins(theta, u, vlo, vhi):
    return (4 - (12 * theta - 5 * u), (1 + vlo) - (u + 2 * theta), 1 - (u + vhi))


g = F(20912, 100000)
b, a, c = F(1532, 10000), F(1898, 10000), F(43, 100)

print("A4  5g>1:", 5 * g > 1, " 4g<=1:", 4 * g <= 1, " 1/5<g<1/4:", F(1, 5) < g < F(1, 4))
Th, u = F(5126, 10000), F(4304, 10000)
print("A5  (Theta-g)/2 < g:", (Th - g) / 2 < g, " (Theta-g)/2 =", float((Th - g) / 2),
      " < b:", (Th - g) / 2 < b, " (1-3a)/a =", float((1 - 3 * a) / a))
print("A6  v-range [3b,3a] =", 3 * b, 3 * a, " margins:", margins(Th, u, 3 * b, 3 * a))
print("    L-min over [3b,3a]:", float(min((9 + 5 * 3 * b) / 22, (9 - 5 * 3 * a) / 12)),
      " Theta below it:", Th < min((9 + 5 * 3 * b) / 22, (9 - 5 * 3 * a) / 12))
print("    mark slot: c <= u:", c <= u, " u <= Theta:", u <= Th)

Th2, u2 = F(518, 1000), F(444, 1000)
ylo, yhi = F(164, 1000), F(179, 1000)
vlo, vhi = b + 2 * ylo, 2 * yhi + a
g2 = F(20913, 100000)
print("A7  v-range:", vlo, vhi, " margins:", margins(Th2, u2, vlo, vhi),
      " c<u:", c < u2, " (Theta-g)/2<g:", (Th2 - g2) / 2 < g2)

# A8: existence of u  <=>  theta < L(v).  Fourier-Motzkin by hand:
#   (12 theta - 4)/5 < 1 + v - 2 theta  <=>  22 theta < 9 + 5 v
#   (12 theta - 4)/5 < 1 - v            <=>  12 theta < 9 - 5 v
# Grid check of the equivalence (exact rationals).
bad = 0
for i in range(0, 201):
    v = F(i, 200)
    for j in range(0, 401):
        th = F(j, 400)
        lo = (12 * th - 4) / 5
        hi = min(1 + v - 2 * th, 1 - v)
        if (lo < hi) != (th < L(v)):
            bad += 1
print("A8  grid mismatches:", bad, " crossing at v=9/17:", L(F(9, 17)) == F(9, 17))

# A9: max(L(1/2+d), L(1/2-d)) = L(1/2+d) = min((11.5+5d)/22,(6.5-5d)/12), 0<=d<=1/10
bad = 0
for i in range(0, 1001):
    d = F(i, 10000)
    lhs = max(L(F(1, 2) + d), L(F(1, 2) - d))
    rhs = min((F(23, 2) + 5 * d) / 22, (F(13, 2) - 5 * d) / 12)
    if lhs != L(F(1, 2) + d) or lhs != rhs:
        bad += 1
print("A9  grid mismatches:", bad)

# A10: |w + (1/2 - w) s - 1/2| = (1/2 - w)|s - 1| <= |s - 1|/2
bad = 0
for i in range(0, 50):
    w = F(i, 100)
    for j in range(0, 301):
        s = F(j, 100)
        if abs(w + (F(1, 2) - w) * s - F(1, 2)) > abs(s - 1) / 2:
            bad += 1
print("A10 grid mismatches:", bad)

# Double-sieve switch: at v=1/2 and theta=23/44 the slot interval degenerates to a point.
th = F(23, 44)
print("DS  (12th-4)/5 =", (12 * th - 4) / 5, " 3/2-2th =", F(3, 2) - 2 * th)

# Rank 3 / rank 4 geometry at g.
print("R3  second-largest exponent <= (1-g)/2 =", float((1 - g) / 2), "< 2/5:", (1 - g) / 2 < F(2, 5),
      "; largest in [1/3, 1-2g] =", float(1 - 2 * g))
print("R4  single <= 1-3g =", float(1 - 3 * g), "< 2/5:", 1 - 3 * g < F(2, 5),
      "; pair in [2g, 1-2g] =", float(2 * g), float(1 - 2 * g))

# U3 sieve parameters
for th in (F(1, 2), F(9, 17)):
    print("U3  theta =", float(th), " s_up = theta/b =", float(th / b),
          " s_low range = [", float((th - a) / b), ",", float((th - b) / b), "]",
          " theta-2b =", float(th - 2 * b), ">= a:", th - 2 * b >= a)
