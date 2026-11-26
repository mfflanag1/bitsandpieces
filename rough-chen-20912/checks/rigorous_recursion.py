"""Directed (rigorous) lower bounds for the shell double-sieve corrections H(s), h(s).

Independent implementation of the inequality system (Wu, Acta Arith. 114 (2004), Prop. 2 and
Lemma 5.1, shell version; three-prime switched loss repriced at Maynard's grouped level):

  seed   H(s) >= Psi(s,S) + H(S) + 1/2 int_{1-1/s}^{1-1/S} h(St)/(t(1-t)) dt
                [+ 1/2 int_{1/S}^{1-2/s} (log(s(1-t)-1) + h(s(1-t)))/(t(1-t)) dt  if 1/S<1-2/s]
         2 < s < 3 < S < 4,  S(1-1/s) >= 2
  T_h    h(s) >= h(S) + int_{s-1}^{S-1} H(v)/v dv            2 <= s <= S <= 8
  T_H    H(s) >= H(S) + int_{s-1}^{S-1} h(v)/v dv            3 <= s <= S <= 8
  mono   H nonincreasing on [1,8]; h nonincreasing on [2,8]; H, h >= 0.
  Psi(s,S) = 1/2 int_{1-1/s}^{1-1/S} log(St-1)/(t(1-t)) dt - int_2^{S-1} log(t-1)/t dt - Loss
  Loss <= C0*Raw - Saving,  Raw = int_{1/S}^{1/s} log(yS) log(1/(sy))/y^2 dy,
  Saving = int_{x<=y<=z in [1/S,1/s]} (C0 - F) dx dy dz/(x y^2 z) >= cube sum,
  F = Omega((2-x-y-z)/y)/(2 theta(x+y+z)),  theta(sig) = max(1/2, min(23/44,(6.5-2.5|sig-1|)/12)),
  Omega(w) = sup_{w'>=w} omega(w'),  C0 >= sup F.

Rigour: arb (python-flint) for all one-dimensional integrals, logarithms and the Buchstab table;
the cube sum for Saving in IEEE double with monotone per-cube bounds (Jensen for the convex
weight 1/(x y^2 z)) and a final factor (1 - 1e-9).  The values are carried as integers in
units of 10^-15, every product and weight rounded down.  The tail cap omega(u) <= .561522 for
u >= 4 is Wu's Lemma 2.10 (published); on [1,4] omega is enclosed from closed forms.
Usage: python3 -I -B rigorous_recursion.py [--M 100] [--n 150] [--group 1] [--passes 60]
"""
import argparse, json, time, pathlib
from fractions import Fraction
import numpy as np
from flint import arb, acb, ctx

ctx.prec = 128
UNIT = 10**15
PI2_12 = arb.pi()**2/12
TAIL_CAP = arb('0.561522')        # Wu, Lemma 2.10: omega(u) <= .561522 for u >= 3.5


def Q(x):
    f = Fraction(x)
    return arb(f.numerator)/arb(f.denominator)


def floor_int(x):
    v = (x*UNIT).lower()
    f = v.floor()
    return int(f.unique_fmpz())


# ---------------------------------------------------------------- Buchstab omega upper table
def omega_ball(u):
    """Enclosure (as an arb whose upper bound dominates omega) on an arb ball u in [1,4].
    If the ball meets a breakpoint (2 or 3) the enclosures of both adjacent closed forms
    are joined; each closed form is analytic across the breakpoint, so the union covers omega."""
    up = float(u.upper())
    lo_ = float(u.lower())
    parts = []
    if lo_ <= 2.0 + 1e-9:
        parts.append(1/u)
    if up >= 2.0 - 1e-9 and lo_ <= 3.0 + 1e-9:
        parts.append((1 + (u - 1).log())/u)
    if up >= 3.0 - 1e-9:
        W = 1 + (u - 1).log() + (u - 2).log()*(u - 1).log() + acb(2 - u).polylog(2).real + PI2_12
        parts.append(W/u)
    out = parts[0]
    for p_ in parts[1:]:
        out = out.union(p_)
    return out


def omega_point_or_ball(u):
    return omega_ball(u)


def omega_mean_value(a0, a1):
    """Mean-value enclosure of omega on [a0,a1] (exact rationals as arb):
    omega(m) + omega'([a0,a1]) * [-r, r],  omega'(u) = (omega(u-1) - omega(u))/u  (u > 2),
    omega'(u) = -1/u^2 (u < 2).  Both one-sided derivatives are enclosed by the union."""
    m = (a0 + a1)/2
    r = (a1 - a0)/2
    ball = arb(m, r)
    up, lo_ = float(ball.upper()), float(ball.lower())
    ders = []
    if lo_ <= 2.0 + 1e-9:
        ders.append(-1/ball**2)
    if up >= 2.0 - 1e-9:
        ders.append((omega_ball(ball - 1) - omega_ball(ball))/ball)
    d = ders[0]
    for x in ders[1:]:
        d = d.union(x)
    return omega_ball(arb(m)) + d*arb(0, r)


def build_Omega(step_den=4000, wmax=4):
    """Omega_up[k] >= sup_{w >= 1 + k/step_den} omega(w)."""
    n = (wmax - 1)*step_den
    sups = []
    for k in range(n):
        a0 = Q(Fraction(step_den + k, step_den))
        a1 = Q(Fraction(step_den + k + 1, step_den))
        sups.append(omega_mean_value(a0, a1).upper())
    out = [None]*(n + 1)
    run = TAIL_CAP.upper()          # sup over [4, inf) <= .561522 (Wu)
    out[n] = run
    for k in range(n - 1, -1, -1):
        run = max(run, sups[k])
        out[k] = run
    # floats rounded up
    return np.array([np.nextafter(float(x), np.inf) for x in out]), step_den


# ---------------------------------------------------------------- one-dimensional pieces
def P1(s, S):
    f = lambda t, an: (acb(S)*t - 1).log(analytic=an)/(t*(1 - t))
    return (acb.integral(f, acb(1 - 1/s), acb(1 - 1/S))/2).real


def P2(S):
    R = S - 2
    return R.log()*(1 + R).log() + acb(-R).polylog(2).real + PI2_12


def P3(s, S):
    a, b = 1/S, 1 - 2/s
    if not (a < b):
        return arb(0)
    f = lambda t, an: (acb(s)*(1 - t) - 1).log(analytic=an)/(t*(1 - t))
    return (acb.integral(f, acb(a), acb(b))/2).real


def Raw(s, S):
    f = lambda y, an: (y*acb(S)).log(analytic=an)*(1/(acb(s)*y)).log(analytic=an)/y**2
    return acb.integral(f, acb(1/S), acb(1/s)).real


# ---------------------------------------------------------------- grouped saving (cube sum)
def theta_np(sig, grouped):
    if not grouped:
        return np.full_like(sig, 0.5)
    d = np.abs(sig - 1.0)
    return np.maximum(0.5, np.minimum(23/44, (6.5 - 2.5*d)/12))


def saving(sf, Sf, C0, Om, den, n, grouped):
    lo, hi = 1/Sf, 1/sf
    h = (hi - lo)/n
    idx = np.arange(n)
    total = 0.0
    for i in range(n):
        x0 = lo + i*h
        J, K = np.meshgrid(idx, idx, indexing='ij')
        sel = (J >= i) & (K >= J)
        J, K = J[sel], K[sel]
        y0 = lo + J*h
        z0 = lo + K*h
        # region type: full cube, prism, or sixth
        vol = np.full(J.shape, h**3)
        xc = np.full(J.shape, x0 + h/2)
        yc = y0 + h/2
        zc = z0 + h/2
        a = (J == i) & (K > J)      # x<=y in cube: half, centroid x0+h/3, y0+2h/3
        vol[a] = h**3/2
        xc[a] = x0 + h/3
        yc[a] = y0[a] + 2*h/3
        b = (J > i) & (K == J)      # y<=z: half, centroid y0+h/3, z0+2h/3
        vol[b] = h**3/2
        yc[b] = y0[b] + h/3
        zc[b] = z0[b] + 2*h/3
        c = (J == i) & (K == J)     # x<=y<=z: sixth, centroid h/4, h/2, 3h/4
        vol[c] = h**3/6
        xc[c] = x0 + h/4
        yc[c] = y0[c] + h/2
        zc[c] = z0[c] + 3*h/4
        mu = vol/(xc*yc*yc*zc)                   # Jensen lower bound of the cell mass
        smin = x0 + y0 + z0
        smax = smin + 3*h
        ymax = y0 + h
        arg = (2 - smax)/ymax - 1e-12
        k = np.floor((arg - 1.0)*den).astype(int)
        k = np.clip(k, 0, len(Om) - 1)
        Omega_up = Om[k]
        th_min = np.minimum(theta_np(smin, grouped), theta_np(smax, grouped))
        Fbar = Omega_up/(2*th_min)
        total += np.sum(np.maximum(C0 - Fbar, 0.0)*mu)
    return total*(1 - 1e-9)


# ---------------------------------------------------------------- iteration
def run(M, n, grouped, passes, seeds, log=print, omega_const=None, use_p3=True):
    Om, den = build_Omega()
    if omega_const is not None:
        Om = np.full_like(Om, float(omega_const))
    top = 8*M
    tw = [0]*(top + 2)            # transfer weights log(j/(j-1)) floored
    for j in range(M + 1, top + 2):
        tw[j] = floor_int((Q(Fraction(j, j - 1))).log())
    seed_data = []
    t0 = time.time()
    for (s100, S100) in seeds:
        s, S = Q(Fraction(s100, 100)), Q(Fraction(S100, 100))
        sf, Sf = s100/100, S100/100
        if not (sf < 3 < Sf < 4 and Sf*(1 - 1/sf) >= 2 and sf > 2):
            continue
        # C0: sup of F over the region is <= Omega(2s-3)/(2*1/2)
        w_min = 2*sf - 3
        kk = int(np.floor((w_min - 1.0 - 1e-12)*den))
        C0f = float(Om[max(kk, 0)])
        C0 = arb(C0f)
        p1, p2, raw = P1(s, S), P2(S), Raw(s, S)
        p3 = P3(s, S) if use_p3 else arb(0)
        sav = saving(sf, Sf, C0f, Om, den, n, grouped)
        psi = p1 + p3 - p2 - C0*raw + arb(sav)
        # feedback weights in units of 1/UNIT, panels of the function grid
        def panels(scale_f, v0f, v1f):
            """exact rational panel ends; weight = 1/2 int (1/v + 1/(scale-v)) dv, floored."""
            out = []
            j0 = int(np.floor(v0f*M))
            j1 = int(np.ceil(v1f*M))
            for j in range(j0, j1):
                l = max(v0f, Fraction(j, M))
                r = min(v1f, Fraction(j + 1, M))
                if r <= l:
                    continue
                wt = ((Q(r)/Q(l)).log() + ((Q(scale_f) - Q(l))/(Q(scale_f) - Q(r))).log())/2
                out.append((j + 1, floor_int(wt)))
            return out
        sF, SF = Fraction(s100, 100), Fraction(S100, 100)
        fb = panels(SF, SF*(1 - 1/sF), SF - 1)
        if use_p3 and 1/SF < 1 - 2/sF:
            fb += panels(sF, Fraction(2), sF*(1 - 1/SF))
        seed_data.append((s100*M//100, S100*M//100, floor_int(psi), fb, float(psi.lower())))
    log(f'  {len(seed_data)} seeds prepared in {time.time()-t0:.1f}s')
    H = [0]*(top + 1)
    hh = [0]*(top + 1)
    for it in range(passes):
        oldH, oldh = H[:], hh[:]
        for (i, iS, psi, fb, _) in seed_data:
            val = psi + H[iS] + sum(hh[j]*w for j, w in fb)//UNIT
            if val > H[i]:
                H[i] = val
        for i in range(top - 1, M - 1, -1):
            inc = 0
            if i >= 3*M:
                j = i - M + 1
                if j - 1 >= 2*M:
                    inc = hh[j]*tw[j]//UNIT
            H[i] = max(H[i], H[i + 1] + inc)
        for i in range(top - 1, 2*M - 1, -1):
            j = i - M + 1
            inc = H[j]*tw[j]//UNIT if j - 1 >= M else 0
            hh[i] = max(hh[i], hh[i + 1] + inc)
        if H == oldH and hh == oldh:
            log(f'  converged after {it+1} passes')
            break
    return H, hh, seed_data


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--M', type=int, default=100)
    ap.add_argument('--n', type=int, default=150)
    ap.add_argument('--group', type=int, default=1)
    ap.add_argument('--passes', type=int, default=200)
    ap.add_argument('--seeds', default='recursion_float_M100.json')
    ap.add_argument('--spread', type=int, default=2)
    ap.add_argument('--omega-const', default=None)
    ap.add_argument('--no-p3', action='store_true')
    ap.add_argument('--archived-seeds', action='store_true', help='the 30 (s,S) pairs of the Nov-21/22 certificate')
    args = ap.parse_args()
    here = pathlib.Path(__file__).parent
    best = json.load(open(here/args.seeds))['grouped' if args.group else 'ungrouped']['best']
    seeds = set()
    for s, (S, _, _) in best.items():
        s100, S100 = round(float(s)*100), round(S*100)
        for d in range(-args.spread, args.spread + 1):
            seeds.add((s100, S100 + d))
    seeds = sorted(seeds)
    if args.archived_seeds:
        PART = [376, 374, 373, 371, 369, 367, 366, 364, 362, 360, 358, 356, 354, 352, 349, 347, 345, 342, 339, 337, 334, 331, 328, 325, 322, 319, 315, 311, 308, 304]
        seeds = list(zip(range(240, 300, 2), PART))
    M = args.M
    H, hh, sd = run(M, args.n, bool(args.group), args.passes, seeds, omega_const=args.omega_const, use_p3=not args.no_p3)
    out = {k: H[int(round(k*M))]/UNIT for k in (2.0, 2.2, 2.4, 2.6, 2.8, 3.0)}
    print('grouped' if args.group else 'ungrouped', f'M={M} n={args.n}')
    print('  certified lower bounds  H(2)=%.12f  H(3)=%.12f  h(3)=%.12f' % (H[2*M]/UNIT, H[3*M]/UNIT, hh[3*M]/UNIT))
    print('  H at s=2.0..3.0:', {k: round(v, 12) for k, v in out.items()})
    print('  integers (units 1e-15): H(2)=%d H(3)=%d h(3)=%d' % (H[2*M], H[3*M], hh[3*M]))
    best_seed = max(sd, key=lambda t: t[2])
    print('  largest psi seed (s,S index, psi):', best_seed[0], best_seed[1], best_seed[4])
    json.dump({'M': M, 'n': args.n, 'grouped': args.group, 'H': H, 'h': hh, 'UNIT': UNIT},
              open(here/(f'recursion_rig_M{M}_n{args.n}_g{args.group}' + ('_arch' if args.archived_seeds else '') + ('_oc' if args.omega_const else '') + ('_nop3' if args.no_p3 else '') + '.json'), 'w'))


if __name__ == '__main__':
    main()
