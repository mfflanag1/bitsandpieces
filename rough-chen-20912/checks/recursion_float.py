"""NON-rigorous float model of the shell double-sieve recursion (Wu Lemma 5.1 + Prop 2,
three-prime switch repriced at Maynard's grouped level).  Independent implementation.

Unknowns: lower bounds H(s) (upper-sieve improvement) and h(s) (lower-sieve improvement).
Rules (s, S grid values):
  seed   H(s) >= Psi(s,S) + H(S) + 1/2 int_{1-1/s}^{1-1/S} h(St)/(t(1-t)) dt,
         2 <= s < 3 < S < 4 (<=5),  S(1-1/s) >= 2
  T_h    h(s) >= h(S) + int_{s-1}^{S-1} H(v)/v dv          (2 <= s <= S)
  T_H    H(s) >= H(S) + int_{s-1}^{S-1} h(v)/v dv          (3 <= s <= S; h=0 below 2)
  mono   H nonincreasing on [1,8], h nonincreasing on [2,8], H=h=0 at 8.
Psi(s,S) = -int_2^{S-1} log(t-1)/t dt + 1/2 int_{1-1/s}^{1-1/S} log(St-1)/(t(1-t)) dt - Loss(s,S)
Loss = int_{1/S<=x<=y<=z<=1/s} Omega((2-x-y-z)/y) / (2 theta(x+y+z)) dx dy dz/(x y^2 z)
theta(sig) = max(1/2, min(23/44, (6.5-2.5|sig-1|)/12))    (grouped=True)  or 1/2 (grouped=False)
Omega(w) = sup_{w'>=w} omega(w')  (Buchstab).
"""
import sys
import numpy as np
from numpy.polynomial.legendre import leggauss

# ---------------- Buchstab omega on a fine grid ----------------
STEP = 1e-4
U = np.arange(1.0, 12.0 + STEP/2, STEP)
W = np.ones_like(U)                       # W(u) = u*omega(u)
i2 = int(round(1.0/STEP))
for i in range(i2, len(U) - 1):           # W'(u) = W(u-1)/(u-1) for u >= 2
    if U[i] < 2.0 - 1e-12:
        continue
    j = i - i2
    f0 = W[j]/U[j]
    f1 = W[j + 1]/U[j + 1]
    W[i + 1] = W[i] + STEP*(f0 + f1)/2
OMEGA = W/U
SUF = np.maximum.accumulate(OMEGA[::-1])[::-1]


def omega(w):
    return np.interp(w, U, OMEGA)


def Omega_sup(w):
    w = np.asarray(w, dtype=float)
    out = np.interp(np.maximum(w, 1.0), U, SUF)
    return out


def theta_of(sig, grouped=True):
    if not grouped:
        return np.full_like(sig, 0.5)
    d = np.abs(sig - 1.0)
    return np.maximum(0.5, np.minimum(23/44, (6.5 - 2.5*d)/12))


XG, WG = leggauss(40)


def gl(f, a, b, n=40):
    if b <= a:
        return 0.0
    x = (b - a)/2*XG + (a + b)/2
    return (b - a)/2*np.sum(WG*f(x))


def gl_pieces(f, pts, sub=8):
    tot = 0.0
    for a, b in zip(pts[:-1], pts[1:]):
        edges = np.linspace(a, b, sub + 1)
        for c, d in zip(edges[:-1], edges[1:]):
            tot += gl(f, c, d)
    return tot


def P1(s, S):
    return 0.5*gl_pieces(lambda t: np.log(S*t - 1)/(t*(1 - t)), [1 - 1/s, 1 - 1/S])


def P2(S):
    return gl_pieces(lambda t: np.log(t - 1)/t, [2.0, S - 1])


def loss(s, S, grouped=True, ny=200, nsig=400):
    lo, hi = 1/S, 1/s
    ys = np.linspace(lo, hi, ny + 1)
    yc = (ys[:-1] + ys[1:])/2
    hy = ys[1] - ys[0]
    tot = 0.0
    for y in yc:
        # sigma range for fixed middle y: x in [lo,y], z in [y,hi]
        smin, smax = lo + 2*y, y + y + hi if False else y + 2*0 + 0  # placeholder
        smin = lo + y + y
        smax = y + y + hi
        sg = np.linspace(smin, smax, nsig + 1)
        sc = (sg[:-1] + sg[1:])/2
        hs = sg[1] - sg[0]
        c = sc - y
        xlo = np.maximum(lo, c - hi)
        xhi = np.minimum(y, c - y)
        ok = xhi > xlo
        K = np.where(ok, (np.log(xhi/(c - xhi)) - np.log(xlo/(c - xlo)))/c, 0.0)
        f = Omega_sup((2 - sc)/y)/(2*theta_of(sc, grouped))
        tot += np.sum(f*K)*hs/y**2*hy
    return tot


def raw_loss(s, S, cap):
    return cap*gl_pieces(lambda y: np.log(y*S)*np.log(1/(s*y))/y**2, [1/S, 1/s])


def psi(s, S, grouped=True):
    return -P2(S) + P1(s, S) - loss(s, S, grouped)


def run(M=100, grouped=True, passes=60, s_seeds=None, S_grid=None, verbose=False):
    top = 8*M
    Hs = np.zeros(top + 1)
    hs = np.zeros(top + 1)
    grid = np.arange(top + 1)/M
    if s_seeds is None:
        s_seeds = [k/M for k in range(int(2.2*M), 3*M)]
    if S_grid is None:
        S_grid = [k/M for k in range(3*M + 1, 4*M)]
    # precompute psi for admissible pairs
    table = {}
    for s in s_seeds:
        for S in S_grid:
            if S*(1 - 1/s) >= 2 and s < 3 < S:
                table[(s, S)] = psi(s, S, grouped)
    for it in range(passes):
        newH = Hs.copy()
        for (s, S), ps in table.items():
            # feedback 1/2 int_{1-1/s}^{1-1/S} h(St)/(t(1-t)) dt, v=St in [S(1-1/s), S-1], kernel (1/v+1/(S-v))
            v0, v1 = S*(1 - 1/s), S - 1
            j0, j1 = int(np.floor(v0*M)), int(np.ceil(v1*M))
            fb = 0.0
            for j in range(j0, j1):
                l, r = max(v0, j/M), min(v1, (j + 1)/M)
                if r <= l:
                    continue
                wt = 0.5*(np.log(r/l) + np.log((S - l)/(S - r)))
                fb += wt*hs[j + 1]
            iS = int(round(S*M))
            val = ps + Hs[iS] + fb
            i = int(round(s*M))
            newH[i] = max(newH[i], val)
        # T_H for s>=3 and monotonicity
        for i in range(top - 1, M - 1, -1):
            inc = 0.0
            if i >= 3*M:
                j = i - M + 1          # v in [(j-1)/M, j/M]
                if j > 2*M:
                    inc = hs[j]*np.log(j/(j - 1))
            newH[i] = max(newH[i], newH[i + 1] + inc)
        newh = hs.copy()
        for i in range(top - 1, 2*M - 1, -1):
            j = i - M + 1
            inc = newH[j]*np.log(j/(j - 1)) if j > M else 0.0
            newh[i] = max(newh[i], newh[i + 1] + inc)
        Hs, hs = newH, newh
        if verbose and it % 10 == 0:
            print(it, Hs[2*M], Hs[3*M], hs[3*M])
    return Hs, hs, table


if __name__ == '__main__':
    M = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    for grouped in (False, True):
        Hs, hs, table = run(M=M, grouped=grouped)
        best = max(table.items(), key=lambda kv: kv[1])
        print('grouped' if grouped else 'ungrouped', 'M', M,
              'H(2)=%.12f H(2.4)=%.12f H(3)=%.12f h(3)=%.12f' % (Hs[2*M], Hs[int(2.4*M)], Hs[3*M], hs[3*M]))
        # which seed produced H(2.4)?
