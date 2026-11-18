"""Gate 1 numerical check: mergeable histories (count-state designs).

k = 1: binary outcomes, success prob p; the design at depth n depends only on the
success count s, so designs are lattice nodes (n, s) with reach probability
C(n,s) p^s q^(n-s).

U(B)  = sum of the B largest reach probabilities. Upper bound on long-run speed
        (expected on-path nodes run per period), Proposition 1(i) of the paper.
L(B)  = exact expected one-period advance of the best band policy found
        S = {(n,s): n < N, |s - n p| <= w(n)}, w(n) = a*sqrt(n) + b, |S| <= B.
        Repeating it every period from the current frontier is a valid policy, so
        L(B) is a lower bound on the long-run speed.
Truncation is asserted. Prints U, L, their ratio and local log-log slopes; theory says both ~ B^(2/3).
k = 2 (three outcome classes, state = two counts): U(B) only, slope ~ 1/2.
"""
import math
import numpy as np
from scipy.special import gammaln


def topB_sum_k1(p, Bs, nmax, nsd=9.0):
    q = 1 - p
    vals = []
    for n in range(nmax):
        sd = math.sqrt(max(n * p * q, 1e-12))
        lo = max(0, int(n * p - nsd * sd) - 1)
        hi = min(n, int(n * p + nsd * sd) + 1)
        s = np.arange(lo, hi + 1)
        lp = gammaln(n + 1) - gammaln(s + 1) - gammaln(n - s + 1) + s * math.log(p) + (n - s) * math.log(q)
        vals.append(np.exp(lp))
    peak_last = vals[-1].max()
    v = np.sort(np.concatenate(vals))[::-1]
    c = np.cumsum(v)
    for B in Bs:  # truncation check: B-th largest must exceed every prob at depth >= nmax
        assert v[B - 1] > peak_last, (B, v[B - 1], peak_last)
    return {B: c[B - 1] for B in Bs}


def band_advance_k1(p, N, a, b):
    """Exact E[advance] in one period for the band S, and |S|."""
    q = 1 - p
    mass = np.array([1.0])  # mass[s] = P(at (n,s), all earlier nodes in S)
    size = 0
    adv = 0.0
    for n in range(N):
        w = a * math.sqrt(n) + b
        s = np.arange(n + 1)
        inside = np.abs(s - n * p) <= w
        size += int(inside.sum())
        m = np.where(inside, mass, 0.0)
        adv += m.sum()
        new = np.zeros(n + 2)
        new[:-1] += m * q
        new[1:] += m * p
        mass = new
    return adv, size


def best_band_k1(p, B):
    best = (0.0, None)
    for a in [0.0, 0.5, 1.0, 1.5, 2.0]:
        for b in [0.5, 1.0, 2.0, 4.0, 8.0]:
            # largest N with size <= B (sizes increase in N); bisection
            lo, hi = 1, 4 * int(B ** (2 / 3)) + 50
            while lo < hi:
                mid = (lo + hi + 1) // 2
                _, sz = band_advance_k1(p, mid, a, b)
                if sz <= B:
                    lo = mid
                else:
                    hi = mid - 1
            adv, sz = band_advance_k1(p, lo, a, b)
            if adv > best[0]:
                best = (adv, (lo, a, b, sz))
    return best


def topB_sum_k2(ps, Bs, nmax, nsd=7.0):
    p1, p2, p3 = ps
    vals = []
    lg = [math.lgamma(i + 1) for i in range(nmax + 2)]
    for n in range(nmax):
        r1 = int(nsd * math.sqrt(n * p1 * (1 - p1))) + 2
        r2 = int(nsd * math.sqrt(n * p2 * (1 - p2))) + 2
        out = []
        for i in range(max(0, int(n * p1) - r1), min(n, int(n * p1) + r1) + 1):
            for j in range(max(0, int(n * p2) - r2), min(n - i, int(n * p2) + r2) + 1):
                k = n - i - j
                out.append(lg[n] - lg[i] - lg[j] - lg[k]
                           + i * math.log(p1) + j * math.log(p2) + k * math.log(p3))
        vals.append(np.exp(np.array(out)))
    v = np.sort(np.concatenate(vals))[::-1]
    c = np.cumsum(v)
    return {B: c[B - 1] for B in Bs}


if __name__ == "__main__":
    for p in (0.5, 0.8):
        Bs = [10, 100, 1000, 10000, 100000]
        U = topB_sum_k1(p, Bs, nmax=12000)
        print(f"k=1, p={p}")
        prev = None
        for B in Bs:
            line = f"  B={B:>8d}  U(B)={U[B]:10.2f}  U/B^(2/3)={U[B] / B ** (2 / 3):.4f}"
            if B <= 10000:
                L, arg = best_band_k1(p, B)
                line += f"  L(B)={L:9.2f}  L/U={L / U[B]:.3f}  band(N,a,b,|S|)={arg}"
            if prev:
                line += f"  slope_U={math.log(U[B] / U[prev]) / math.log(B / prev):.3f}"
            prev = B
            print(line)
    ps = (0.4, 0.35, 0.25)
    Bs = [100, 1000, 10000, 100000]
    U = topB_sum_k2(ps, Bs, nmax=700)
    print(f"k=2, p={ps}")
    prev = None
    for B in Bs:
        line = f"  B={B:>8d}  U(B)={U[B]:9.2f}  U/B^(1/2)={U[B] / B ** 0.5:.4f}"
        if prev:
            line += f"  slope_U={math.log(U[B] / U[prev]) / math.log(B / prev):.3f}"
        prev = B
        print(line)
