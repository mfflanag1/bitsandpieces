#!/usr/bin/env python3
"""Exact recomputation of the examples and a randomized test of the theorem
in paper/ordos-63-order-information.pdf. Python 3 standard library only.

Written on 13 December 2026 from the statements in PROOF.md and in
anonymous-two-item-sharp/PROOF.md, independently of the two replay.cjs files. A law is a list of (probability, value) pairs. All arithmetic
is rational. The last line printed is ALL CHECKS PASSED.
"""
from fractions import Fraction as F
from itertools import permutations
import random

half = F(1, 2)


def E(law, f):
    return sum(p * f(x) for p, x in law)


# ---------- single choice -------------------------------------------------
def known_one(laws, order):
    v = F(0)
    for i in reversed(order):
        v = E(laws[i], lambda x: max(x, v))
    return v


def worst_known(laws, S):
    return min(known_one(laws, o) for o in permutations(S)) if S else F(0)


def bellman_W(laws, S, memo):
    S = frozenset(S)
    if not S:
        return F(0)
    if S not in memo:
        memo[S] = min(E(laws[i], lambda x, i=i: max(x, bellman_W(laws, S - {i}, memo))) for i in S)
    return memo[S]


def adversary_vs_threshold(laws, S, memo, gmemo):
    """Least value of the threshold rule against an order chooser that picks
    the next label after seeing all earlier labels and values."""
    S = frozenset(S)
    if not S:
        return F(0)
    if S not in gmemo:
        best = None
        for i in S:
            w = bellman_W(laws, S - {i}, memo)
            g = adversary_vs_threshold(laws, S - {i}, memo, gmemo)
            v = E(laws[i], lambda x: x if x >= w else g)
            best = v if best is None else min(best, v)
        gmemo[S] = best
    return gmemo[S]


def labeled_uniform_opt(laws, S, memo):
    S = frozenset(S)
    if not S:
        return F(0)
    if S not in memo:
        memo[S] = sum(E(laws[i], lambda x, i=i: max(x, labeled_uniform_opt(laws, S - {i}, memo))) for i in S) / len(S)
    return memo[S]


def anonymous_uniform_opt(laws):
    """Optimal single-choice value when only values are seen and the order
    is uniform. Exhaustive over the tree of observed value histories."""
    n = len(laws)
    # joint outcomes: (probability, tuple of values in arrival order)
    outcomes = []
    for order in permutations(range(n)):
        def rec(k, p, vals):
            if k == n:
                outcomes.append((p / F(len(list(permutations(range(n))))), tuple(vals)))
                return
            for q, x in laws[order[k]]:
                rec(k + 1, p * q, vals + [x])
        rec(0, F(1), [])

    def value(prefix, mass):
        # mass: outcomes consistent with the observed prefix (unnormalised)
        k = len(prefix)
        stop = sum(p for p, v in mass) * prefix[-1] if k else None
        if k == n:
            return stop
        groups = {}
        for p, v in mass:
            groups.setdefault(v[k], []).append((p, v))
        cont = sum(value(prefix + (x,), g) for x, g in groups.items())
        return cont if stop is None else max(stop, cont)

    return value((), outcomes)


random.seed(63)
trials = 0
for _ in range(400):
    n = random.randint(1, 5)
    laws = []
    for _i in range(n):
        k = random.randint(1, 3)
        ws = [random.randint(1, 5) for _ in range(k)]
        laws.append([(F(w, sum(ws)), F(random.randint(0, 12), random.randint(1, 4))) for w in ws])
    S = range(n)
    memo, gmemo, umemo = {}, {}, {}
    W = worst_known(laws, list(S))
    assert bellman_W(laws, S, memo) == W                       # Bellman recursion = min over orders
    assert adversary_vs_threshold(laws, S, memo, gmemo) >= W   # threshold rule guarantees W
    assert labeled_uniform_opt(laws, S, umemo) >= W            # labelled uniform order is no worse
    trials += 1
print(f"labelled single choice: {trials} random instances, n <= 5: recursion, threshold guarantee and uniform comparison hold")

# ---------- hidden labels: the two-item example ----------------------------
X = [(half, F(1)), (half, F(3))]
Y = [(half, F(0)), (half, F(1))]
assert known_one([X, Y], [0, 1]) == 2 and known_one([X, Y], [1, 0]) == 2
anon = anonymous_uniform_opt([X, Y])
assert anon == F(15, 8), anon
assert labeled_uniform_opt([X, Y], range(2), {}) == 2
print("hidden labels: X in {1,3}, Y in {0,1}: both announced orders give 2, anonymous uniform order gives", anon)


# ---------- hidden labels, two variables: the exact loss --------------------
# Theorem 7 of the note. X arrives first with probability p. R is computed by
# enumerating every deterministic acceptance rule on the union of the supports
# (the payoff is linear in the acceptance probabilities, so these suffice).
def two_hidden(lawX, lawY, p):
    EX, EY = E(lawX, lambda x: x), E(lawY, lambda x: x)
    vals = sorted({x for _, x in lawX} | {x for _, x in lawY})
    best = None
    for mask in range(1 << len(vals)):
        acc = {v for i, v in enumerate(vals) if mask >> i & 1}
        r = p * E(lawX, lambda x: x if x in acc else EY) + (1 - p) * E(lawY, lambda x: x if x in acc else EX)
        best = r if best is None or r > best else best
    W = min(E(lawX, lambda x: max(x, EY)), E(lawY, lambda x: max(x, EX)))
    return best, W


def sharp_family(a, b, eps):
    """sqrt(p) : sqrt(1-p) = a : b. Returns the laws of the sharp example and p."""
    w, t = F(a, a + b), F(a * b, (a + b) ** 2)
    lawX = [(F(b, a + b), w), (F(a, a + b), F(0))]
    lawY = [(1 - eps, w), (eps, w + (1 - w) / eps)]
    return lawX, lawY, F(a * a, a * a + b * b), t


for a, b in ((1, 1), (3, 4), (4, 3), (5, 12)):
    for eps in (F(1, 2), F(1, 10), F(1, 1000)):
        lawX, lawY, p, t = sharp_family(a, b, eps)
        assert E(lawX, lambda x: x) == t and E(lawY, lambda x: x) == 1
        R, W = two_hidden(lawX, lawY, p)
        delta = p * (1 - p) * (a * a + b * b) / F((a + b) ** 2)   # (sqrt p + sqrt(1-p))^2 = (a+b)^2/(a^2+b^2)
        assert W == 1 and R == 1 - (1 - eps) * delta, (a, b, eps, R, W)
        if (a, b) == (1, 1):
            assert delta == F(1, 8) and R == F(7, 8) + eps / 8
assert two_hidden(X, Y, half) == (F(15, 8), F(2))

rng2 = random.Random(63)
checked = below = 0
for _ in range(3000):
    def rand_law():
        k = rng2.randint(1, 3)
        ws = [rng2.randint(1, 4) for _ in range(k)]
        xs = rng2.sample(range(0, 7), k)
        return [(F(wt, sum(ws)), F(x)) for wt, x in zip(ws, xs)]
    lawX, lawY = rand_law(), rand_law()
    num = rng2.randint(1, 8)
    p = F(num, 9)
    R, W = two_hidden(lawX, lawY, p)
    if W == 0:
        continue
    # R > (1 - delta_p) W  <=>  (W - R) (sqrt p + sqrt(1-p))^2 < p (1-p) W, and
    # (sqrt p + sqrt(1-p))^2 = 1 + 2 sqrt(p(1-p)); compare without square roots.
    lhs, rhs = W - R, p * (1 - p) * W
    if lhs > 0:   # otherwise R >= W and the bound is immediate
        below += 1
        # lhs (1 + 2 s) < rhs with s = sqrt(p(1-p))  <=>  2 s lhs < rhs - lhs
        assert rhs - lhs > 0 and 4 * p * (1 - p) * lhs * lhs < (rhs - lhs) ** 2, (lawX, lawY, p)
    # the loss formula: L - R is the sum over common atoms in (t, 1) after normalization
    EX, EY = E(lawX, lambda x: x), E(lawY, lambda x: x)
    (lo, plo, llo), (hi, phi, lhi) = sorted(((EX, p, lawX), (EY, 1 - p, lawY)), key=lambda z: z[0])
    L = p * E(lawX, lambda x: max(x, EY)) + (1 - p) * E(lawY, lambda x: max(x, EX))
    dlo = {x: q for q, x in llo}
    dhi = {x: q for q, x in lhi}
    M = sum(min(plo * (hi - x) * dlo[x], phi * (x - lo) * dhi[x]) for x in dlo if x in dhi and lo < x < hi)
    assert L - R == M, (lawX, lawY, p)
    checked += 1
print(f"hidden labels, two variables: sharp examples exact at four biases; strict bound and loss formula hold on {checked} random instances ({below} with R < W)")

# ---------- capacity two: the four-item example ----------------------------
def known_cap(laws, order, K):
    v = [F(0)] * (K + 1)
    for i in reversed(order):
        v = [F(0)] + [E(laws[i], lambda x, k=k: max(v[k], x + v[k - 1])) for k in range(1, K + 1)]
    return v


A = [(half, F(4)), (half, F(6))]
B = [(half, F(5)), (half, F(7))]
C = [(half, F(4)), (half, F(7))]
Xd = [(F(1), F(11, 2))]
L4 = {'A': A, 'B': B, 'C': C, 'X': Xd}
table = {''.join(o): known_cap(L4, o, 2)[2] for o in permutations('ABCX')}
assert len(table) == 24
wk = min(table.values())
assert wk == F(95, 8) and table['XABC'] == F(95, 8) and table['XBAC'] == F(95, 8)
argmin = sorted(o for o, v in table.items() if v == wk)
row = lambda f: ' '.join(str(table[o] * 32) for o in sorted(table) if o[0] == f)
assert row('A') == '398 384 400 396 384 392' and row('B') == '398 384 400 396 384 392'
assert row('C') == '402 396 402 396 392 392' and row('X') == '380 384 380 384 384 384'
abc, bac = known_cap(L4, 'ABC', 2), known_cap(L4, 'BAC', 2)
assert (abc[1], abc[2], bac[1], bac[2]) == (F(50, 8), F(95, 8), F(51, 8), F(94, 8))
take = (F(11, 2) + abc[1] + F(11, 2) + bac[1]) / 2
skip = (abc[2] + bac[2]) / 2
assert take == skip == F(189, 16) < wk


def uniform_cap(S, k, memo):
    S = frozenset(S)
    if not S or k == 0:
        return F(0)
    if (S, k) not in memo:
        memo[(S, k)] = sum(E(L4[i], lambda x, i=i: max(uniform_cap(S - {i}, k, memo), x + uniform_cap(S - {i}, k - 1, memo))) for i in S) / len(S)
    return memo[(S, k)]


u = uniform_cap('ABCX', 2, {})
assert u == F(293, 24) > wk
print(f"capacity two: worst announced order {wk} at {argmin}; mixture of XABC and XBAC caps every policy at {take}; labelled uniform order {u}")
print("ALL CHECKS PASSED")
