"""Independent checks written for the results-repo folder (26 Nov 2026).

1. U(B) for the binary count class (k = 1), computed a second way: all binomial
   reach probabilities C(n,s) p^s q^(n-s) within +-10 sd of the mean at every depth
   n < nmax, top-B sum by np.partition (no sorting, no heap). Extends the paper's
   Table 2 from B = 1e5 to B = 1e6 and compares U/B^(2/3) with the heuristic constant
   (sqrt3/2)(pi p q)^(-1/3).
2. Proposition 1(iv): the exact long-run speed of the paper's cycle policy (finite
   class, state = last binary outcome, p = 1/2, B = 2) by an exact dynamic programme
   over one cycle in rational arithmetic, against the proved bound 2 - 3/g and
   U(2) = 3/2.

Usage: python3 -I -B independent_checks.py   (about 1 minute; needs numpy, scipy)
"""
import math
from fractions import Fraction

import numpy as np
from scipy.special import gammaln


def topB_k1(p, Bs, nmax, nsd=10.0):
    q = 1 - p
    chunks = []
    for n in range(nmax):
        sd = math.sqrt(n * p * q)
        lo = max(0, int(n * p - nsd * sd) - 1)
        hi = min(n, int(n * p + nsd * sd) + 1)
        s = np.arange(lo, hi + 1)
        lp = (gammaln(n + 1) - gammaln(s + 1) - gammaln(n - s + 1)
              + s * math.log(p) + (n - s) * math.log(q))
        chunks.append(lp)
    lp_all = np.concatenate(chunks)
    # largest log-prob at the last depth, and the largest log-prob dropped by the window
    # (window edge at +-10 sd has log-prob below -50 relative to the peak)
    peak_last = chunks[-1].max()
    out = {}
    for B in Bs:
        idx = np.argpartition(-lp_all, B - 1)[:B]
        top = lp_all[idx]
        assert top.min() > peak_last, ("truncation", B)
        out[B] = float(np.sum(np.exp(np.sort(top))))
    return out


def heuristic_const(p):
    return math.sqrt(3) / 2 * (math.pi * p * (1 - p)) ** (-1 / 3)


def cycle_advance(g):
    """Exact E[advance over one cycle of g periods] for the policy in the proof of
    Proposition 1(iv). Slot 1 runs the frontier node every period (g depths). Slot 2
    spends g runs on layers a, a+1, ... with candidate sets of size 2 or 1; layer a has
    size 2; a size-2 layer is followed by a size-1 layer with probability 1/2 (the two
    cached outcomes agree), otherwise by a size-2 layer; size 1 stays size 1. Every
    completed layer contains the on-path node; a half-run size-2 layer contains it with
    probability 1/2. Returns g + E[completed layers + half-layer hit]."""
    half = Fraction(1, 2)
    # e1[r] = r (size-1 layers: one completed layer per run); e2[r] = expected further
    # depths with r runs left at a fresh size-2 layer
    e2 = [Fraction(0), half]  # r = 0; r = 1 is a half-run size-2 layer
    for r in range(2, g + 1):
        e2.append(1 + half * (r - 2) + half * e2[r - 2])
    return g + e2[g]


if __name__ == "__main__":
    print("1. U(B), k = 1 (independent top-B computation)")
    for p in (0.5, 0.8):
        Bs = [10, 100, 1000, 10000, 100000, 1000000]
        U = topB_k1(p, Bs, nmax=26000)
        c = heuristic_const(p)
        print(f"  p={p}: heuristic constant (sqrt3/2)(pi p q)^(-1/3) = {c:.5f}")
        prev = None
        for B in Bs:
            r = U[B] / B ** (2 / 3)
            line = f"    B={B:>8d}  U(B)={U[B]:11.3f}  U/B^(2/3)={r:.5f}  rel.gap to const={r / c - 1:+.5f}"
            if prev:
                line += f"  local slope={math.log(U[B] / U[prev]) / math.log(B / prev):.4f}"
            prev = B
            print(line)
    print()
    print("2. Proposition 1(iv): exact long-run speed of the cycle policy (B = 2, U(2) = 3/2)")
    for g in (1, 2, 3, 4, 5, 10, 100, 1000):
        A = cycle_advance(g)
        v = A / g
        bound = 2 - Fraction(3, g)
        assert v >= bound, (g, v, bound)
        print(f"    g={g:>5d}  exact speed={float(v):.6f}  proved bound 2-3/g={float(bound):+.6f}"
              f"  beats U(2)=1.5: {v > Fraction(3, 2)}"
              + (f"  (= {v})" if g <= 5 else ""))
