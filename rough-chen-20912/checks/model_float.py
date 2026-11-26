"""Floating-point (high-precision, NON-rigorous) model of the final rough-Chen coefficient.

Independent implementation from the formulas reconstructed in VERIFY.md.  Purpose: find the
true (limiting) values of each term, to compare with the archived directed bounds and to
size the error budget for the rigorous enclosures.  Nothing is imported from the archive.
"""
import sys
import numpy as np
from mpmath import mp, mpf, log, quad, euler, exp

mp.dps = 30
B, A = mpf('0.1532'), mpf('0.1898')          # strip [N^b, N^a)
THETA_D, LONG_D, C_MARK = mpf('0.5126'), mpf('0.4304'), mpf('0.43')
H3, H2 = mpf('0.007561690123'), mpf('0.019442025575')


def Lam(delta):
    """Maynard grouped level as a function of |v-1/2| (max over the two orientations)."""
    delta = abs(delta)
    if delta >= mpf('0.1'):
        return mpf('0.5')
    return max(mpf('0.5'), min((mpf('11.5') + 5*delta)/22, (mpf('6.5') - 5*delta)/12))


def R_of(g, h3=H3, H2_=H2):
    return 4*(log((mpf(1)/2 - g)/g) + h3 + H2_*log(2*g/(mpf(1)/2 - g)))


def I2(u):
    return log(u - 1) if u > 2 else mpf(0)


def I3(u):
    if u <= 3:
        return mpf(0)
    return quad(lambda t: log(u*(1 - t) - 1)/(t*(1 - t)), [1/u, 1 - 2/u])/3


def I4(u):
    if u <= 4:
        return mpf(0)
    return quad(lambda t: I3(u*(1 - t))/(t*(1 - t)), [1/u, 1 - 3/u])/4


def buchstab_W(u):
    """u*omega(u) via the delay equation, u <= 6."""
    if u <= 2:
        return mpf(1)
    if u <= 3:
        return 1 + log(u - 1)
    k = int(u) if u != int(u) else int(u) - 1
    return buchstab_W(mpf(k)) + quad(lambda t: buchstab_W(t - 1)/(t - 1), [k, u])


def omega(u):
    return buchstab_W(u)/u


def E_pen(theta):
    up = theta/B - 1
    if up <= 2:
        return mpf(0)
    return 2/theta*quad(lambda s: log(s - 1)/s, [2, up])


def L_mark(theta):
    end = min(A, theta - 2*B)
    if end <= B:
        return mpf(0)
    return quad(lambda x: log((theta - x)/B - 1)/(x*(theta - x)), [B, end])


def strip_gain(theta):
    return max(mpf(0), L_mark(theta) - E_pen(theta))


def rank3_density(w, g):
    """Density of the largest exponent w of a rank-3 product (symmetric 1/3! measure)."""
    if w < 1 - 2*w:  # impossible
        return mpf(0)
    lo = max(g, 1 - 2*w)
    hi = min(w, 1 - w - g)
    if hi <= lo:
        return mpf(0)
    c = 1 - w
    inner = (log(hi/(c - hi)) - log(lo/(c - lo)))/c
    return inner/(2*w)


def rank3_integral(phi, g):
    """integral of phi(theta(w)) d mu_3 with theta = Lam(w - 1/2)."""
    w0, w1 = mpf(1)/3, 1 - 2*g
    brk = sorted(set([w0, mpf('0.4'), mpf(1)/2, mpf(9)/17, 1 - g - 0*g, (1 - g)/2, w1]))
    brk = [x for x in brk if w0 <= x <= w1]
    return quad(lambda w: phi(Lam(w - mpf(1)/2))*rank3_density(w, g), brk)


def rank4_integral(phi_vec, g, n=240):
    """Midpoint rule in (v1,a,b) coordinates, vectorised; phi_vec acts on numpy theta arrays."""
    g = float(g)
    total = 0.0
    v_lo, v_hi = 2*g, 1 - 2*g
    hv = (v_hi - v_lo)/n
    for i in range(n):
        v1 = v_lo + (i + 0.5)*hv
        c1, c2 = v1/2, (1 - v1)/2
        A1, B1 = c1 - g, c2 - g
        if A1 <= 0 or B1 <= 0:
            continue
        ha, hb = 2*A1/n, 2*B1/n
        a = -A1 + (np.arange(n) + 0.5)*ha
        b = -B1 + (np.arange(n) + 0.5)*hb
        aa, bb = np.meshgrid(a, b, indexing='ij')
        lam = np.maximum(np.maximum(lam_vec(abs(v1 - 0.5)), lam_vec(np.abs(aa + bb))), lam_vec(np.abs(aa - bb)))
        w = 1.0/((c1*c1 - aa*aa)*(c2*c2 - bb*bb))
        total += np.sum(phi_vec(lam)*w)*ha*hb*hv
    return total/24


def lam_vec(d):
    d = np.asarray(d, dtype=float)
    out = np.minimum((11.5 + 5*d)/22, (6.5 - 5*d)/12)
    return np.where(d >= 0.1, 0.5, np.maximum(0.5, out))


def debit(g, theta=THETA_D, c=C_MARK, cap=mpf('0.568')):
    J = cap*quad(lambda y: log(y/B)*log(A/y)/y**2, [B, A])
    T = 2/(3*c - 1)*quad(lambda h: (c - h)/(h*(theta - h)), [g, c])
    return J*T/2, J, T


def main():
    g = mpf(sys.argv[1]) if len(sys.argv) > 1 else mpf('0.20912')
    u = 1/g
    R = R_of(g)
    i3, i4 = I3(u), I4(u)
    M_buch = buchstab_W(u) - 1 - log(u - 1)
    print('g', g, 'u', u)
    print('R(g)', R)
    print('I3', i3, 'I4', i4, 'I3+I4', i3 + i4, 'Buchstab u*omega-1-log(u-1)', M_buch)
    base = R - 4*(i3 + i4)
    print('half-level coefficient R-4(I3+I4)', base)
    G3 = rank3_integral(lambda th: 4 - 2/th, g)
    # rank-4 gain by vectorised midpoint at two resolutions
    G4a = rank4_integral(lambda th: 4 - 2/th, g, 120)
    G4b = rank4_integral(lambda th: 4 - 2/th, g, 240)
    mass4a = rank4_integral(lambda th: np.ones_like(th), g, 120)
    mass4b = rank4_integral(lambda th: np.ones_like(th), g, 240)
    print('G3', G3, 'G4(120)', G4a, 'G4(240)', G4b, 'mass4(120,240)', mass4a, mass4b)
    print('grouped minorant', base + G3 + G4b)
    # strip saving: tabulate strip_gain on a theta grid for the rank-4 vectorised use
    ths = np.linspace(0.5, 9/17, 401)
    sg = np.array([float(strip_gain(mpf(t))) for t in ths])
    print('strip gain at theta=1/2, 23/44, 9/17:', float(strip_gain(mpf(1)/2)), float(strip_gain(mpf(23)/44)), float(strip_gain(mpf(9)/17)))
    print('L(1/2),E(1/2)', float(L_mark(mpf(1)/2)), float(E_pen(mpf(1)/2)))
    S3 = rank3_integral(strip_gain, g)
    S4 = rank4_integral(lambda th: np.interp(th, ths, sg), g, 240)
    print('S3', S3, 'S4', S4, 'S', S3 + S4)
    D, J, T = debit(g)
    print('debit', D, 'J', J, 'T_g', T)
    final = base + G3 + G4b + S3 + S4 - D
    print('FINAL (float model)', final)


if __name__ == '__main__':
    main()
