"""Median-band repricing of the shared three-marker debit (the extra estimate used at .20913).

On the sub-band y in [.164,.179] of the middle strip mark, the group qrs has exponent
v in [.4812,.5478]; Maynard Prop 5.3 with total level .518 and long slot .444 applies
(margins checked below in exact rationals).  The saving relative to the level-.5126
envelope is (.568/2) W(B) [T_g(.5126) - T_g(.518)].
"""
from fractions import Fraction as F
from flint import arb, acb, ctx

ctx.prec = 128


def Q(x):
    f = F(x)
    return arb(f.numerator)/arb(f.denominator)


B, A, C = Q('0.1532'), Q('0.1898'), Q('0.43')


def T(g, theta):
    c = C
    return 2/(3*c - 1)*((c/theta)*(c/g).log() + (c/theta - 1)*((theta - g)/(theta - c)).log())


def maynard_margins(theta, u, vmin, vmax):
    theta, u, vmin, vmax = map(F, (theta, u, vmin, vmax))
    return (4 - (12*theta - 5*u), (1 + vmin) - (u + 2*theta), 1 - (u + vmax))


def median_saving(g, y0='0.164', y1='0.179', theta_new='0.518', u='0.444', theta_old='0.5126'):
    bF, aF = F('0.1532'), F('0.1898')
    vmin = bF + 2*F(y0)
    vmax = 2*F(y1) + aF
    mg = maynard_margins(theta_new, u, vmin, vmax)
    if not all(m > 0 for m in mg):
        raise ArithmeticError(('Maynard margins', mg))
    if not (F('0.43') < F(u) and (F(theta_new) - F(g if isinstance(g, str) else 0)) >= 0):
        raise ArithmeticError('mark/long-slot condition')
    WB = acb.integral(lambda y, an: (y/acb(B)).log(analytic=an)*(acb(A)/y).log(analytic=an)/y**2,
                      acb(Q(y0)), acb(Q(y1))).real
    gg = Q(g) if isinstance(g, str) else g
    dT = T(gg, Q(theta_old)) - T(gg, Q(theta_new))
    return Q('0.568')/2*WB*dT


if __name__ == '__main__':
    import sys
    g = sys.argv[1] if len(sys.argv) > 1 else '0.20913'
    print('Maynard margins (exact):', [str(m) for m in maynard_margins('0.518', '0.444', F('0.1532') + 2*F('0.164'), 2*F('0.179') + F('0.1898'))])
    gg = Q(g)
    print('T_old - T_new', T(gg, Q('0.5126')) - T(gg, Q('0.518')))
    print('median-band saving', median_saving(gg))
