import sys
sys.path.insert(0, '.')
import mpmath as mp
from merge_check import params, is_prime, rows_from, transport, sqfree_part_is
mp.mp.dps = 80
LMAX = 200000
print("p & D & (b,d,M) & digits(e) & H & kappa_p & t0 & l1 & l3")
for p in [q for q in range(11, 100) if is_prime(q)]:
    P = params(p)
    kap = mp.log(P['c0'])/P['T']
    assert abs(mp.log(P['c0']) - mp.atanh(mp.sqrt(mp.mpf(P['d'])/P['b']))) < mp.mpf(10)**-50
    firsts = {}
    for ell in range(5, LMAX, 2):
        if len(firsts) == (2 if P['shift'] is not None else 1): break
        r4 = ell % 4
        if r4 in firsts or not is_prime(ell): continue
        if r4 == 3 and P['shift'] is None: continue
        t0 = 0 if r4 == 1 else P['shift']
        m = (ell+1)//2
        ph = m*P['rho'] + mp.mpf(t0)/P['H']
        j = -int(mp.nint(ph))
        if abs(ph + j) < kap:
            ex = P['H']*j + t0
            rr = rows_from(P, m, ex, 1 << (ell+2)) if ell < 60000 else 'float-only'
            assert rr is not None
            firsts[r4] = (ell, 'exact' if rr != 'float-only' else 'float')
    print(p, P['D'], (P['b'], P['d'], P['M']), len(str(P['e'])), P['H'], mp.nstr(kap, 4),
          P['shift'], firsts.get(1), firsts.get(3))
# the k = 63 example at p = 13 and k = 9 example
P = params(13)
for ell in (61, 7):
    m = (ell+1)//2
    t0 = 0 if ell % 4 == 1 else P['shift']
    ph = m*P['rho'] + mp.mpf(t0)/P['H']
    j = -int(mp.nint(ph))
    print(13, ell, rows_from(P, m, P['H']*j + t0, 1 << (ell+2)))
