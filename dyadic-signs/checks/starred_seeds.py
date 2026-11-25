"""Exact rebuild of the five Table 1 seeds that table.py locates only in floating point."""
import sys, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mpmath as mp
from merge_check import params, rows_from
mp.mp.dps = 80
for p, ell in [(47, 130643), (53, 85661), (53, 147107), (59, 136849), (89, 146197)]:
    t = time.time()
    P = params(p)
    kap = mp.log(P['c0']) / P['T']
    t0 = 0 if ell % 4 == 1 else P['shift']
    m = (ell + 1) // 2
    ph = m * P['rho'] + mp.mpf(t0) / P['H']
    j = -int(mp.nint(ph))
    assert abs(ph + j) < kap
    rr = rows_from(P, m, P['H'] * j + t0, 1 << (ell + 2))
    assert rr is not None
    print(f"p={p} ell={ell}: exact two-split certificate verified; max summand digits "
          f"{int(max(x.bit_length() for x in rr[0] + rr[1]) * 0.30103) + 1}; {time.time()-t:.1f}s", flush=True)
