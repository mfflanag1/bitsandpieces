"""Directed (rigorous) enclosure of the final rough-Chen coefficient.

Independent implementation (nothing imported from the archive).  Formula, in units of
H = |I| S(N)/log^2 N, at cutoff g in (1/5, 1/4):

  C_g/H >= R(g) - 4 M(g) + G3 + G4 + S3 + S4 - D + o(1)

  R(g) = 4[log((1/2-g)/g) + h3 + H2 log(2g/(1/2-g))]          forward Wu-shell minorant
  M(g) = u w(u) - 1 - log(u-1),  u = 1/g                       rank-3 + rank-4 mass (Buchstab)
  Gk   = int (4 - 2/theta) d mu_k                              Maynard grouped release, rank k
  Sk   = int (L(theta) - E(theta))_+ d mu_k                    one-mark strip saving, rank k
  D    = (.568/2) J0 T_g                                       shared three-marker debit
  theta(x) = max over groups of Lam(|v-1/2|), Lam(d) = max(1/2, min((11.5+5d)/22, (6.5-5d)/12))

Rigour model.
 * All one-dimensional quantities (R, M, G3, S3, D and the strip function L-E) are computed
   in arb ball arithmetic (python-flint), integrals by acb.integral (rigorous Gauss-Legendre
   with analytic-continuation error bounds; branch cuts checked through the analytic flag).
 * The rank-4 integrals G4, S4 are three-dimensional.  They are bounded below (and above) by
   cell sums in IEEE-754 double precision using only +,-,*,/ and comparisons, with per-cell
   monotone/interval bounds, and the final double sum is multiplied by (1 - 1e-9) (resp.
   (1 + 1e-9)).  The total relative rounding error of the sum is < 1e-11, so the result is a
   rigorous bound under IEEE-754 semantics.  The strip function enters the cells only through
   arb-certified bin minima/maxima.
Usage:  python3 -I -B rigorous_final.py <g as p/q or decimal> [--h3 X --H2 Y] [--n NV NA NB]
"""
import argparse
from fractions import Fraction
import numpy as np
from flint import arb, acb, ctx

ctx.prec = 128
NAN = acb('nan')


def Q(x):
    """Exact rational -> tight arb ball."""
    f = Fraction(x)
    return arb(f.numerator)/arb(f.denominator)


B, A = Q('0.1532'), Q('0.1898')
HALF = Q('1/2')
PI2_12 = arb.pi()**2/12


def lo(x):
    return Fraction(float(x.lower())) if False else x.lower()


# ---------------------------------------------------------------- elementary helpers
def clog(z, an):
    return z.log(analytic=an)


def li2(z, an):
    """Li_2 on balls; refuse (nan) in analytic mode if the ball meets Re z >= 1/2 band
    near the cut [1, inf).  All arguments used here have real part <= .56."""
    if an:
        re = z.real
        if re.upper() > 0.9:
            return NAN
    return z.polylog(2)


def Lam_arb(d):
    """Lam on an exact nonnegative arb point (used only at breakpoints)."""
    r = (Q('11.5') + 5*d)/22
    f = (Q('6.5') - 5*d)/12
    return max(HALF, min(r, f))


# ---------------------------------------------------------------- strip function L - E
def L_closed(th, an=False):
    """L(theta) = int_b^a log((theta-x)/b - 1)/(x (theta-x)) dx, closed form (dilogs)."""
    c = th - B
    Ai, Bi = acb(A), acb(B)

    def first(x):
        return clog(c/Bi, an)*clog(x, an) - li2(x/c, an)

    def Fw(w):
        return clog(w/Bi, an)**2/2 + li2(Bi/w, an)
    return (first(Ai) - first(Bi) + Fw(th - Bi) - Fw(th - Ai))/th


def E_closed(th, an=False):
    """E(theta) = (2/theta) int_2^{theta/b-1} log(s-1)/s ds, closed form."""
    R = th/acb(B) - 2
    return 2/th*(clog(R, an)*clog(1 + R, an) + li2(-R, an) + acb(PI2_12))


def strip_fun(th, an=False):
    return L_closed(th, an) - E_closed(th, an)


# ---------------------------------------------------------------- Buchstab mass M(g)
def W3(v, an=False):
    """u*omega(u) on [3,4]:  1 + log(v-1) + log(v-2) log(v-1) + Li2(2-v) + pi^2/12."""
    return 1 + clog(v - 1, an) + clog(v - 2, an)*clog(v - 1, an) + li2(2 - v, an) + acb(PI2_12)


def mass_M(g):
    u = 1/g
    if not (u > 4 and u < 5):
        raise ValueError('mass formula needs 4 < 1/g < 5')
    W4 = W3(acb(4))
    integ = acb.integral(lambda t, an: W3(t - 1, an)/(t - 1), acb(4), acb(u))
    Wu = W4 + integ
    return (Wu - 1 - acb(u - 1).log()).real


def I3_direct(g):
    u = acb(1/g)
    f = lambda t, an: clog(u*(1 - t) - 1, an)/(t*(1 - t))
    return (acb.integral(f, 1/u, 1 - 2/u)/3).real


# ---------------------------------------------------------------- rank 3 (one-dimensional)
def rank3_pieces(g):
    """(w0, w1, density, theta) pieces on [1/3, 1-2g]; theta is a function of w."""
    wc = (1 - g)/2
    d1 = lambda w, an: clog(w/(1 - 2*w), an)/(w*(1 - w))
    d2 = lambda w, an: clog((1 - w - acb(g))/acb(g), an)/(w*(1 - w))
    t_half = lambda w: acb(HALF)
    t_a = lambda w: (4 + 5*w)/12          # [.4, 1/2-1/34]
    t_b = lambda w: (14 - 5*w)/22         # [1/2-1/34, 1/2]
    t_c = lambda w: (9 + 5*w)/22          # [1/2, 9/17]
    t_d = lambda w: (9 - 5*w)/12          # [9/17, 1-2g]
    p = Q('2/5')
    q1 = HALF - Q('1/34')
    q2 = Q('9/17')
    top = 1 - 2*g
    if not (wc < p and q2 < top):
        raise ValueError('piece ordering')
    return [(arb(1)/3, wc, d1, t_half), (wc, p, d2, t_half), (p, q1, d2, t_a),
            (q1, HALF, d2, t_b), (HALF, q2, d2, t_c), (q2, top, d2, t_d)]


def rank3_integral(g, phi):
    tot = arb(0)
    for w0, w1, dens, th in rank3_pieces(g):
        val = acb.integral(lambda w, an: phi(th(w), an)*dens(w, an), acb(w0), acb(w1))
        tot += val.real
    return tot


def gain_phi(th, an):
    return 4 - 2/th


# ---------------------------------------------------------------- debit
def debit(g, cap=Q('0.568'), theta=Q('0.5126'), c=Q('0.43')):
    J0 = acb.integral(lambda y, an: clog(y/acb(B), an)*clog(acb(A)/y, an)/y**2, acb(B), acb(A)).real
    T = 2/(3*c - 1)*((c/theta)*(c/g).log() + (c/theta - 1)*((theta - g)/(theta - c)).log())
    return cap/2*J0*T, J0, T


# ---------------------------------------------------------------- strip-function bin table
TH0, TH1 = 0.5, 9/17


# |(L-E)''(theta)| <= 140 on [1/2, 9/17]:  with w = theta - x in [.3102, .3763] and
# l(w) = log((w-b)/b)/w,  |l''(w)| <= 1/(w(w-b)^2) + 2/(w^2(w-b)) + 2 log((w-b)/b)/w^3 < 289,
# so |L''| <= 289 log(a/b) < 62;  E = (2/theta) G(theta/b-1), G(y) = int_2^y log(s-1)/s ds,
# |E''| <= 4G/theta^3 + 4G'/(theta^2 b) + 2|G''|/(theta b^2) < 78  (y in [2.26,2.46]).
# We use K = 200.  (A float finite-difference check gives max |(L-E)''| ~ 100.)
STRIP_K = 200


def strip_table(nbins=4000):
    """Certified [min,max] of L-E on bins of [1/2, 9/17]: exact-endpoint arb values and the
    interpolation bound |f - linear| <= K h^2/8 on each bin."""
    edges = np.linspace(TH0, TH1, nbins + 1)
    vals_lo = np.empty(nbins + 1)
    vals_hi = np.empty(nbins + 1)
    for k in range(nbins + 1):
        v = strip_fun(acb(arb(edges[k]))).real          # edges[k] is an exact double
        vals_lo[k] = np.nextafter(float(v.lower()), -np.inf)
        vals_hi[k] = np.nextafter(float(v.upper()), np.inf)
    h = float(np.max(np.diff(edges)))
    corr = STRIP_K*h*h/8*(1 + 1e-6)
    mins = np.minimum(vals_lo[:-1], vals_lo[1:]) - corr
    maxs = np.maximum(vals_hi[:-1], vals_hi[1:]) + corr
    # the bins as used later are [edges[k], edges[k+1]]; edges[0] = 1/2 and edges[-1] = 9/17
    # in double rounding; theta values outside are clipped to the end bins, which is valid
    # because theta in rank-4 cells lies in [Lam(.0818), 9/17] subset of the table range.
    return edges, mins, maxs


def sparse_min_max(mins, maxs):
    tabs_min, tabs_max = [mins], [maxs]
    j = 1
    while (1 << j) <= len(mins):
        pm, pM = tabs_min[-1], tabs_max[-1]
        half = 1 << (j - 1)
        tabs_min.append(np.minimum(pm[:-half], pm[half:]))
        tabs_max.append(np.maximum(pM[:-half], pM[half:]))
        j += 1
    return tabs_min, tabs_max


def range_query(tabs, k0, k1, op):
    length = k1 - k0 + 1
    j = np.floor(np.log2(np.maximum(length, 1))).astype(int)
    out = np.empty(len(k0))
    for jj in np.unique(j):
        sel = j == jj
        t = tabs[jj]
        out[sel] = op(t[k0[sel]], t[k1[sel] - (1 << jj) + 1])
    return out


# ---------------------------------------------------------------- rank 4 (three-dimensional)
def lam_np(d):
    return np.maximum(0.5, np.minimum((11.5 + 5*d)/22, (6.5 - 5*d)/12))


def lam_range(d0, d1):
    """min and max of Lam over [d0,d1] (0<=d0<=d1<0.1); Lam rises to 1/34 then falls."""
    lo_ = np.minimum(lam_np(d0), lam_np(d1))
    hi_ = np.where((d0 <= 1/34) & (d1 >= 1/34), 9/17, np.maximum(lam_np(d0), lam_np(d1)))
    return lo_, hi_


def rank4_bounds(g, nv, na, nb, table):
    """Lower/upper bounds of (mass, G4, S4) for rank 4, reduced domain v1>=1/2, a,b>=0, x8."""
    g = float(g)
    edges, tmin, tmax = table
    nbins = len(tmin)
    tabs_min, tabs_max = sparse_min_max(tmin, tmax)
    v_lo, v_hi = 0.5, 1 - 2*g
    vs = np.linspace(v_lo, v_hi, nv + 1)
    al = np.linspace(0.0, 1.0, na + 1)
    be = np.linspace(0.0, 1.0, nb + 1)
    AL0, BE0 = np.meshgrid(al[:-1], be[:-1], indexing='ij')
    AL1, BE1 = np.meshgrid(al[1:], be[1:], indexing='ij')
    AL0, AL1, BE0, BE1 = AL0.ravel(), AL1.ravel(), BE0.ravel(), BE1.ravel()
    dal, dbe = 1.0/na, 1.0/nb
    res = np.zeros(6)  # mass_lo, mass_hi, G_lo, G_hi, S_lo, S_hi
    for i in range(nv):
        v0, v1 = vs[i], vs[i + 1]
        dv = v1 - v0
        c1lo, c1hi = v0/2, v1/2
        c2lo, c2hi = (1 - v1)/2, (1 - v0)/2
        Alo, Ahi = c1lo - g, c1hi - g     # a = alpha*(c1-g)
        Blo, Bhi = c2lo - g, c2hi - g     # b = beta*(c2-g)
        if Alo <= 0 or Blo < 0:
            Alo = max(Alo, 0.0)
            Blo = max(Blo, 0.0)
        a_min, a_max = AL0*Alo, AL1*Ahi
        b_min, b_max = BE0*Blo, BE1*Bhi
        # weight w*J = (c1-g)(c2-g)/((c1^2-a^2)(c2^2-b^2)),  J from d a d b = J d alpha d beta
        P_lo = c1lo*c1lo - a_max*a_max
        P_hi = c1hi*c1hi - a_min*a_min
        Q_lo = c2lo*c2lo - b_max*b_max
        Q_hi = c2hi*c2hi - b_min*b_min
        wJ_lo = (Alo*Blo)/(P_hi*Q_hi)
        wJ_hi = (Ahi*Bhi)/(P_lo*Q_lo)
        # pairing deviations
        d1lo, d1hi = v0 - 0.5, v1 - 0.5
        d2lo, d2hi = a_min + b_min, a_max + b_max
        d3lo = np.maximum(0.0, np.maximum(a_min - b_max, b_min - a_max))
        d3hi = np.maximum(a_max - b_min, b_max - a_min)
        l1lo, l1hi = lam_range(np.array([d1lo]), np.array([d1hi]))
        l2lo, l2hi = lam_range(d2lo, d2hi)
        l3lo, l3hi = lam_range(d3lo, d3hi)
        th_lo = np.maximum(np.maximum(l1lo[0], l2lo), l3lo)
        th_hi = np.maximum(np.maximum(l1hi[0], l2hi), l3hi)
        vol = dv*dal*dbe
        m_lo = wJ_lo*vol
        m_hi = wJ_hi*vol
        G_lo = (4 - 2/th_lo)*m_lo
        G_hi = (4 - 2/th_hi)*m_hi
        k0 = np.clip(np.floor((th_lo - TH0)/(TH1 - TH0)*nbins).astype(int), 0, nbins - 1)
        k1 = np.clip(np.floor((th_hi - TH0)/(TH1 - TH0)*nbins).astype(int), 0, nbins - 1)
        # guard against float placement at bin edges: widen by one bin each side
        k0 = np.maximum(k0 - 1, 0)
        k1 = np.minimum(k1 + 1, nbins - 1)
        smin = range_query(tabs_min, k0, k1, np.minimum)
        smax = range_query(tabs_max, k0, k1, np.maximum)
        S_lo = np.maximum(smin, 0.0)*m_lo
        S_hi = np.maximum(smax, 0.0)*m_hi
        res += np.array([m_lo.sum(), m_hi.sum(), G_lo.sum(), G_hi.sum(), S_lo.sum(), S_hi.sum()])
    res *= 8.0/24.0
    lo_fac, hi_fac = 1 - 1e-9, 1 + 1e-9
    return {'mass': (res[0]*lo_fac, res[1]*hi_fac), 'G4': (res[2]*lo_fac, res[3]*hi_fac),
            'S4': (res[4]*lo_fac, res[5]*hi_fac)}


# ---------------------------------------------------------------- assembly
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('g')
    ap.add_argument('--h3', default='0.007561690123')
    ap.add_argument('--H2', default='0.019442025575')
    ap.add_argument('--n', nargs=3, type=int, default=[300, 300, 150])
    ap.add_argument('--bins', type=int, default=4000)
    ap.add_argument('--median', action='store_true', help='add the median-band saving (.20913 note)')
    args = ap.parse_args()
    g = Q(args.g)
    gf = Fraction(args.g)
    h3, H2 = Q(args.h3), Q(args.H2)
    R = 4*(((HALF - g)/g).log() + h3 + H2*(2*g/(HALF - g)).log())
    M = mass_M(g)
    I3 = I3_direct(g)
    G3 = rank3_integral(g, gain_phi)
    S3 = rank3_integral(g, lambda th, an: strip_fun(th, an))
    Dv, J0, T = debit(g)
    print(f'g = {gf} ({float(gf)})   h3 = {args.h3}   H2 = {args.H2}')
    print('R(g)          ', R)
    print('M = I3+I4     ', M, '   I3 =', I3, '   I4 = M - I3 =', M - I3)
    print('half-level    ', R - 4*M)
    print('G3 (rank-3 Maynard release)', G3)
    print('S3 (rank-3 strip saving)   ', S3)
    print('J0', J0, ' T_g', T, ' debit D', Dv)
    # strip-function positivity on [1/2, 9/17]
    table = strip_table(args.bins)
    print('strip function min/max over [1/2,9/17]:', table[1].min(), table[2].max())
    if table[1].min() <= 0:
        print('WARNING: strip function not certified positive; (.)_+ handled by max(.,0)')
    r4 = rank4_bounds(gf, *args.n, table)
    print('rank-4 mass [lo,hi]', r4['mass'], '  (Buchstab I4 = %s)' % (M - I3))
    print('G4 [lo,hi]', r4['G4'])
    print('S4 [lo,hi]', r4['S4'])
    lower_1d = (R - 4*M + G3 + S3 - Dv).lower()
    upper_1d = (R - 4*M + G3 + S3 - Dv).upper()
    final_lo = float(lower_1d) + r4['G4'][0] + r4['S4'][0]
    final_hi = float(upper_1d) + r4['G4'][1] + r4['S4'][1]
    # float(lower) may round up by <= 1 ulp of a number of size ~1e-2: subtract 1e-17
    final_lo -= 1e-16
    print('FINAL coefficient enclosure [lo, hi] = [%.10e, %.10e]' % (final_lo, final_hi))
    if args.median:
        import importlib.util, pathlib
        spec = importlib.util.spec_from_file_location('median_band', pathlib.Path(__file__).with_name('median_band.py'))
        mb = importlib.util.module_from_spec(spec); spec.loader.exec_module(mb)
        median_saving = mb.median_saving
        ms = median_saving(g)
        print('median-band saving lower', ms, ' -> final lo with saving %.10e' % (final_lo + float(ms.lower()) - 1e-16))


if __name__ == '__main__':
    main()
