"""Exact caps cap5(7) and cap5(8) — frontier-formula verification at m=5.

Formula predicts: cap5(7) = 2^4 - 1 = 15 (witness: embedded parity_4) and
cap5(8) = 3*2^3 - 1 = 23 (witness: parity staircase z ? par3 : par4).

Method: same forced-bucket pair decomposition as frontier5.py but at the
lower thresholds needed to pin the caps exactly:
- cap5(7): exclude DTsize >= 16 at natsize <= 7. Essential-top candidates
  split into 4-var pairs with union <= 6 and DT-sum >= 15; natsize <= 6
  forces cofactor DTsize <= 11 (verified F1c), so shapes are
  (11, >=4), (10, >=5), (9, >=6), (8, >=7). Inessential-top: DTsize <= 15.
- cap5(8): exclude DTsize >= 24 at natsize <= 8. Pairs union <= 7, sum >= 23;
  natsize <= 7 forces DTsize <= 15 with DTsize = 14 impossible (F3):
  shapes (15, >=8), (13, >=10), (12, >=11). Inessential-top: <= 15.
Every union-passing pair is assembled and its exact DTsize computed.
Also computes the staircase witness exactly.
"""
import json, os
import numpy as np
import worldB as WB
from frontier5 import all_dts4, node_sets

RES = WB.RES

def main():
    print('tables...', flush=True)
    dts = all_dts4()
    ns = node_sets()[4]

    buckets = {}
    for t in range(65536):
        buckets.setdefault(int(dts[t]), {}).setdefault(len(ns[t]), []).append(t)
    def pool(d, cmax):
        return [t for c, v in buckets.get(d, {}).items() if c <= cmax for t in v]

    def exact5(g0, g1):
        tt = g0 | (g1 << 16)
        arr = np.array([(tt >> x) & 1 for x in range(32)], dtype=np.uint8)
        return int(WB.dtsize(arr)), tt

    # ---- staircase witness: z ? par3 : par4 ----
    par4, par3s = 0x6996, 0x9696  # par3 on x0..x2, repeated over x3 (as 4-var tt)
    # par3 as a 4-var function independent of x3: lower 8 bits = par3 = 0x96
    par3_4var = 0x96 | (0x96 << 8)
    d5, stt = exact5(par4, par3_4var)
    nsize = 1 + len(ns[par4] | ns[par3_4var])
    print(f'staircase: DTsize={d5} natsize={nsize} (predict 23, 8)', flush=True)

    results = dict(staircase=dict(dtsize=d5, natsize=nsize, tt=stt))

    # ---- cap5(8): exclude >= 24 ----
    best8, wit8, npairs8 = 23, None, 0
    shapes8 = [(15, range(8, 16)), (13, range(10, 16)), (12, range(11, 16))]
    for d0, d1r in shapes8:
        P0 = pool(d0, 7)
        for d1 in d1r:
            if d1 == 14: continue
            P1 = pool(d1, 7)
            for g0 in P0:
                N0 = ns[g0]
                for g1 in P1:
                    if g0 == g1: continue
                    if len(N0 | ns[g1]) <= 7:
                        npairs8 += 1
                        v, tt = exact5(g0, g1)
                        if v > best8: best8, wit8 = v, tt
    results['cap5_8'] = dict(pairs=npairs8, value=best8,
                             beat_witness=wit8,
                             exact=(wit8 is None and d5 == 23))
    print(f'cap5(8): union-passing pairs with sum>=23: {npairs8}; '
          f'max found beyond 23: {"none" if wit8 is None else best8}', flush=True)

    # ---- cap5(7): exclude >= 16 ----
    best7, wit7, npairs7 = 15, None, 0
    shapes7 = [(11, range(4, 12)), (10, range(5, 11)),
               (9, range(6, 10)), (8, range(7, 9))]
    for d0, d1r in shapes7:
        P0 = pool(d0, 6)
        for d1 in d1r:
            P1 = pool(d1, 6)
            for g0 in P0:
                N0 = ns[g0]
                for g1 in P1:
                    if g0 == g1: continue
                    if len(N0 | ns[g1]) <= 6:
                        npairs7 += 1
                        v, tt = exact5(g0, g1)
                        if v > best7: best7, wit7 = v, tt
    results['cap5_7'] = dict(pairs=npairs7, value=best7,
                             beat_witness=wit7, exact=(wit7 is None))
    print(f'cap5(7): union-passing pairs with sum>=15: {npairs7}; '
          f'max found beyond 15: {"none" if wit7 is None else best7}', flush=True)

    verdict = dict(
        formula_cap5_7=('CONFIRMED: cap5(7) = 15' if wit7 is None
                        else f'REFUTED: cap5(7) = {best7}'),
        formula_cap5_8=('CONFIRMED: cap5(8) = 23' if (wit8 is None and d5 == 23)
                        else f'value: {max(best8, d5)}'))
    results['verdict'] = verdict
    print(json.dumps(verdict, indent=1))
    with open(os.path.join(RES, 'cap5_exact.json'), 'w') as fh:
        json.dump(results, fh, indent=1)

if __name__ == '__main__':
    main()
