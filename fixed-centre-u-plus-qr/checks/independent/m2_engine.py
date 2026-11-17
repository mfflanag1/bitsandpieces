"""Margin 2 (fixed-centre N = u + qr): independent enclosure engine.

Written from the definitions in reverse-p2/DIRECT.md and LOSS.md.  No archived code is
imported or copied.  Run with python3 -I -B (needs mpmath; see requirements.txt).

Method (differs from the archived first-order mesh rules):

 * Coordinates.  X = 1600 x ("doubled ticks"), so every bin [L, R] and its midpoint C are
   integers: bin b = [64+46b, 110+46b], C = 87+46b; the open bin of LOSS.md is [754, 1600].
   The measure dx/x is scale free, so it is dX/X.

 * Bin density.  On a bin put u = (X-C)/C, |u| <= eta = (R-L)/(2C) < 1, and
       p(X) = sum_{i<n1} (-1)^i (X-C)^i / C^(i+1) = (1 - (-u)^n1) / X .
   For n1 even this gives  (1 - eta^n1)/X <= p(X) <= 1/X  on the bin (exact identity).
   Hence for every nonnegative kernel
       INT[p-densities] <= INT[true 1/X densities] <= INT[p-densities] / prod(1 - eta_i^n1_i).

 * Sum density.  p * 1_[L,R] = C^-n1 ( sum_a N^(a)(L) phi_a(.;L) - sum_a N^(a)(R) phi_a(.;R) )
   with N(X) = C^n1 p(X) (integer coefficients), phi_a(X;e) = (X-e)_+^a / a!, and
       phi_a(.;e1) * phi_b(.;e2) = phi_{a+b+1}(.; e1+e2)          (Beta integral).
   Encoding phi_a <-> z^(a+1) turns convolution into multiplication of INTEGER polynomials,
   one polynomial per shift (sum of chosen endpoints).  The density of x_1+...+x_k for
   polynomial bin densities is therefore known EXACTLY as a piecewise polynomial with
   integer numerators and one common integer denominator.  No floating point is involved.

 * Kernels.  The normalised linear-sieve functions Fbar, fbar (DIRECT.md) are enclosed by
   Taylor models (polynomial + rigorous remainder) in mpmath.iv interval arithmetic on the
   cells [n/32, (n+1)/32], integrating the delay equations cell by cell.
"""
from fractions import Fraction
from math import comb, factorial
from mpmath import iv
import mpmath.libmp as libmp

iv.prec = 160                   # working precision of all interval arithmetic (bits)
TOP = 1600                      # x = 1  in doubled ticks
HALF = 800                      # x = 1/2 (direct level d) in doubled ticks


# ----------------------------------------------------------------------------- weights
def read_weights(path):
    """Own parser of weights.txt: {sorted bin tuple: integer weight in units 1e-5}."""
    table = {}
    for line in open(path).read().splitlines():
        if not line.strip():
            continue
        vals = [int(v) for v in line.split()]
        order, bins, w = vals[0], tuple(vals[1:-1]), vals[-1]
        if len(bins) != order or tuple(sorted(bins)) != bins or bins in table or w == 0:
            raise ValueError('bad weight row ' + line)
        table[bins] = w
    return table


# ----------------------------------------------------------------------------- bins
def bin_ends(b, open_top=False):
    L = 64 + 46*b
    R = TOP if (open_top and b == 15) else L + 46
    return L, R


def bin_poly(L, R, n1):
    """Integer data of the degree-(n1-1) density p on [L,R]: returns (C, hw, AL, AR) where
    AL[a+1] = N^(a)(L), AR[a+1] = N^(a)(R)  (index = power of z), N(X) = C^n1 p(X)."""
    if n1 % 2 or (L + R) % 2:
        raise ValueError('n1 must be even and L+R even')
    C = (L + R)//2
    hw = (R - L)//2
    out = []
    for e in (L, R):
        d = e - C
        A = [0]*(n1 + 1)
        for a in range(n1):
            tot = 0
            for i in range(a, n1):
                # (-1)^i * i!/(i-a)! * (e-C)^(i-a) * C^(n1-1-i)
                tot += (-1)**i * (factorial(i)//factorial(i - a)) * d**(i - a) * C**(n1 - 1 - i)
            A[a + 1] = tot
        out.append(A)
    return C, hw, out[0], out[1]


def choose_n1(L, R, tol_exp):
    """Smallest even n1 with eta^n1 <= 10^-tol_exp (exact rational test)."""
    C = (L + R)//2
    hw = (R - L)//2
    n1 = 2
    while Fraction(hw, C)**n1 > Fraction(1, 10**tol_exp):
        n1 += 2
    return n1


def poly_mul(P, Q):
    out = [0]*(len(P) + len(Q) - 1)
    for i, a in enumerate(Q):
        if a:
            for j, b in enumerate(P):
                if b:
                    out[i + j] += a*b
    return out


def poly_addto(dst, src, sign):
    if len(dst) < len(src):
        dst.extend([0]*(len(src) - len(dst)))
    if sign > 0:
        for i, v in enumerate(src):
            dst[i] += v
    else:
        for i, v in enumerate(src):
            dst[i] -= v
    return dst


def append_bin(groups, L, R, AL, AR, cutoff=None):
    """groups: {shift: integer polynomial in z}.  Convolve with one bin."""
    new = {}
    for g, P in groups.items():
        for e, A, sgn in ((L, AL, 1), (R, AR, -1)):
            s = g + e
            if cutoff is not None and s >= cutoff:
                continue
            prod = poly_mul(P, A)
            if s in new:
                poly_addto(new[s], prod, sgn)
            else:
                new[s] = prod if sgn > 0 else [-v for v in prod]
    return new


# ----------------------------------------------------------------------------- intervals
def to_fraction(x_mpf_tuple):
    p, q = libmp.to_rational(x_mpf_tuple)
    return Fraction(p, q)


def lo_frac(x):
    return to_fraction(x._mpi_[0])


def hi_frac(x):
    return to_fraction(x._mpi_[1])


def ivq(num, den=1):
    """Outward-rounded interval of the exact rational num/den (integers)."""
    return iv.mpf(num)/iv.mpf(den)


def ub(x):
    """Point interval at an upper bound of |x|."""
    return abs(x).b


class TM:
    """Taylor model on xi in [-1,1]: sum c[i] xi^i  +- rem  (rem a nonnegative point interval)."""
    __slots__ = ('c', 'rem')

    def __init__(self, c, rem=None):
        self.c = c
        self.rem = iv.mpf(0) if rem is None else rem

    def flip(self):
        return TM([(-v if i % 2 else v) for i, v in enumerate(self.c)], self.rem)

    def sup(self):
        s = iv.mpf(0)
        for v in self.c:
            s += abs(v)
        return s.b

    def at(self, sign):
        s = iv.mpf(0)
        for i, v in enumerate(self.c):
            s += v if (sign > 0 or i % 2 == 0) else -v
        return s + iv.mpf([-1, 1])*self.rem

    def integral(self):
        """Enclosure of int_{-1}^{1} f dxi."""
        s = iv.mpf(0)
        for i in range(0, len(self.c), 2):
            s += self.c[i]*2/(i + 1)
        return s + iv.mpf([-2, 2])*self.rem


def tm_mul(A, B, D):
    c = [iv.mpf(0) for _ in range(D + 1)]
    tail = iv.mpf(0)
    for i, a in enumerate(A.c):
        for j, b in enumerate(B.c):
            if i + j <= D:
                c[i + j] += a*b
            else:
                tail += abs(a*b)
    rem = tail.b + A.rem*(B.sup() + B.rem) + B.rem*A.sup()
    return TM(c, rem.b)


def tm_inv_affine(c0, r, D):
    """TM of 1/(c0 + r xi) on [-1,1], c0 > r > 0 exact intervals."""
    q = r/c0
    if not (q.b < 1):
        raise ArithmeticError('geometric ratio')
    coef = []
    cur = 1/c0
    for i in range(D + 1):
        coef.append(cur)
        cur = -cur*q
    tail = (q**(D + 1))/(c0*(1 - q))
    return TM(coef, ub(tail))


# ----------------------------------------------------------------------------- sieve functions
class SieveTables:
    """Taylor models of Fbar and fbar on the cells [n/32, (n+1)/32], n = 0..399.

    Fbar = 1 on (0,3], fbar = 0 on (0,2];  fbar'(s) = Fbar(s-1)/(s-1) for s > 2,
    Fbar'(s) = fbar(s-1)/(s-1) for s > 3   (DIRECT.md, 'Integer proof', item 1)."""

    def __init__(self, D=14, ncell=400):
        self.D = D
        self.r = iv.mpf(1)/64
        self.F = [None]*ncell
        self.f = [None]*ncell
        zero, one = iv.mpf(0), iv.mpf(1)
        for n in range(ncell):
            cn = iv.mpf(2*n + 1)/64
            if n < 64:
                self.f[n] = TM([zero])
            else:
                left = zero if n == 64 else self.f[n - 1].at(+1)
                self.f[n] = self._step(self.F[n - 32], cn, left)
            if n < 96:
                self.F[n] = TM([one])
            else:
                left = one if n == 96 else self.F[n - 1].at(+1)
                self.F[n] = self._step(self.f[n - 32], cn, left)

    def _step(self, other, cn, left):
        D, r = self.D, self.r
        q = tm_mul(other, tm_inv_affine(cn - 1, r, D), D)       # derivative in s on the cell
        qc = q.c + [iv.mpf(0)]*(D + 1 - len(q.c))
        # antiderivative in s = r * antiderivative in xi; degrees 1..D kept, degree D+1 -> rem
        A = [iv.mpf(0)] + [r*qc[i]/(i + 1) for i in range(D)]
        eps = ub(r*qc[D]/(D + 1))
        Aminus = iv.mpf(0)
        for i, v in enumerate(A):
            Aminus += -v if i % 2 else v
        A[0] = left - Aminus
        rem = 2*eps + 2*r*q.rem
        return TM(A, rem.b)

    def value_right(self, which, n):
        return (self.F if which == 'F' else self.f)[n].at(+1)

    def value_left(self, which, n):
        return (self.F if which == 'F' else self.f)[n].at(-1)


# ----------------------------------------------------------------------------- box integrals for K0
def sum_density_groups(bins, n1s, open_top=False, cutoff=None):
    """Exact data of the density of x_1+..+x_k (polynomial bin densities).
    Returns (groups, Den, corr) with density(X) = Den^-1 sum_g sum_N G_g[N] (X-g)_+^(N-1)/(N-1)!
    and corr = prod(1 - eta_i^n1_i) as an exact Fraction."""
    groups = {0: [1]}
    Den = 1
    corr = Fraction(1)
    for b in bins:
        L, R = bin_ends(b, open_top)
        n1 = n1s[b]
        C, hw, AL, AR = bin_poly(L, R, n1)
        groups = append_bin(groups, L, R, AL, AR, cutoff)
        Den *= C**n1
        corr *= 1 - Fraction(hw, C)**n1
    return groups, Den, corr


def taylor_shift(a, tau):
    """Coefficients of P(tau + xi) from those of P (exact integers)."""
    a = list(a)
    n = len(a)
    for i in range(n - 1):
        for j in range(n - 2, i - 1, -1):
            a[j] += tau*a[j + 1]
    return a


def box_integral(bins, n1s, which, tables):
    """Enclosure of  INT_B G((d-t)/a)/(1-t/d) prod dx_i/x_i  (no symmetry factor),
    G = Fbar ('F') or fbar ('f').  Returns (lower, upper) as mpmath.iv point intervals plus
    the enclosure for the polynomial densities."""
    D = tables.D
    k = len(bins)
    groups, Den, corr = sum_density_groups(bins, n1s)
    T0 = sum(bin_ends(b)[0] for b in bins)
    T1 = sum(bin_ends(b)[1] for b in bins)
    if T1 >= HALF:
        raise ValueError('box reaches the level')
    J = max(len(P) for P in groups.values()) - 2          # top power of tau
    Jf = factorial(J)
    # integer polynomials in tau = X - g :  qI[j] = G_g[j+1] * J!/j!
    qpol = {}
    for g, P in groups.items():
        qpol[g] = [(P[j + 1] if j + 1 < len(P) else 0)*(Jf//factorial(j)) for j in range(J + 1)]
    scale = iv.mpf(Den)*iv.mpf(Jf)
    total = iv.mpf(0)
    for Xc in range(T0 + 1, T1, 2):                        # single-tick cells [Xc-1, Xc+1]
        n = (HALF - Xc - 1)//2                             # s-cell: s in [n/32,(n+1)/32]
        if 2*n + 1 != HALF - Xc:
            raise ArithmeticError('cell alignment')
        if which == 'f' and n < 64:
            continue                                       # fbar = 0 for s <= 2
        loc = [0]*(J + 1)
        for g, q in qpol.items():
            tau = Xc - g
            if tau <= 0:
                continue
            if tau < 1:
                raise ArithmeticError('knot inside a cell')
            sh = taylor_shift(q, tau)
            for i in range(J + 1):
                loc[i] += sh[i]
        coef = [iv.mpf(v)/scale for v in loc[:D + 1]]
        tail = sum(abs(v) for v in loc[D + 1:])
        rho = TM(coef, ub(iv.mpf(tail)/scale))
        G = (tables.F if which == 'F' else tables.f)[n].flip()      # xi_s = -xi
        A = iv.mpf(HALF - Xc)                              # 800/(800 - X) = (800/A)/(1 - xi/A)
        # 1/(A - xi): coefficients A^-(i+1), tail A^-(D+1)/(A-1)
        ic = []
        cur = 1/A
        for i in range(D + 1):
            ic.append(cur)
            cur = cur/A
        inv = TM(ic, ub(cur/(1 - 1/A)))
        kern = tm_mul(G, inv, D)
        prod = tm_mul(kern, rho, D)
        total += HALF*prod.integral()
    lower = total.a
    upper = (total.b*iv.mpf(corr.denominator)/iv.mpf(corr.numerator)).b
    return lower, upper, total
