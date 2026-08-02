"""Verification of the four computed base facts consumed by Theorem D
(O1 at n=5), using verification-grade implementations (dtsize_v2, robdd_v2).

 (F1) n=4 frontier caps: BDD* <= 4 => DTsize <= 6; <=5 => <=7; <=6 => <=11.
 (F2) DTsize = 15 at n=4 only for the two full-affine functions (Lemma A,
      checked computationally as well).
 (F3) every n=4 function with DTsize = 14 has BDD* = 8 (the single-defect
      classification; Prop B says BDD* = 3n-4 = 8).
 (F4) hypercube edge-isoperimetry at n=4: every S with 2 <= |S| <= 14 has
      cut(S) >= 6 > 4 (used to force |S| = 1 in the DTsize = 14
      classification).
Also recorded: max DTsize among non-affine functions with BDD* = 7.
"""
import itertools, json, os
import numpy as np
from verify_worldB import dtsize_v2, robdd_v2

RES = os.path.join(os.path.dirname(__file__), '..', 'results')

def to_arr(tt, m):
    return np.array([(tt >> x) & 1 for x in range(1 << m)], dtype=np.uint8)

def main():
    orders = [list(o) for o in itertools.permutations(range(4))]
    log, fails = [], 0
    def chk(name, cond):
        nonlocal fails
        log.append(('PASS' if cond else 'FAIL', name))
        if not cond: fails += 1

    maxdt = {}          # BDD* value -> max DTsize
    dt15, dt14_bad = [], []
    max_dt_b7_nonaffine = 0
    affine_full = set()
    for c in (0, 1):
        t = 0
        for x in range(16):
            t |= ((bin(x).count('1') + c) % 2) << x
        affine_full.add(t)
    for tt in range(65536):
        if tt in (0, 0xFFFF): continue
        a = to_arr(tt, 4)
        d = dtsize_v2(a)
        b = min(robdd_v2(a, o) for o in orders)
        if d > maxdt.get(b, 0): maxdt[b] = d
        if d == 15: dt15.append(tt)
        if d == 14 and b != 8: dt14_bad.append(tt)
        if d > max_dt_b7_nonaffine and b == 7 and tt not in affine_full:
            max_dt_b7_nonaffine = d
    chk('F1a: BDD*<=4 => DTsize<=6', max(maxdt.get(k, 0) for k in (1,2,3,4)) <= 6)
    chk('F1b: BDD*=5 => DTsize<=7', maxdt.get(5, 0) <= 7)
    chk('F1c: BDD*=6 => DTsize<=11', maxdt.get(6, 0) <= 11)
    chk('F2: DTsize=15 only for the 2 full-affine functions',
        sorted(dt15) == sorted(affine_full))
    chk('F3: DTsize=14 => BDD*=8 (no exceptions)', dt14_bad == [])
    # F4: exhaustive isoperimetry at n=4
    worst = 99
    for S in range(1, 65536):
        k = bin(S).count('1')
        if k < 2 or k > 14: continue
        cut = 0
        for x in range(16):
            if (S >> x) & 1:
                for i in range(4):
                    y = x ^ (1 << i)
                    if not ((S >> y) & 1): cut += 1
        if cut < worst: worst = cut
    chk('F4: min cut over 2<=|S|<=14 is >= 6', worst >= 6)
    out = dict(maxdt_per_bddstar={str(k): maxdt[k] for k in sorted(maxdt)},
               max_dt_b7_nonaffine=max_dt_b7_nonaffine,
               min_cut_mid_sizes=worst)
    with open(os.path.join(RES, 'kernel5_base.json'), 'w') as fh:
        json.dump(out, fh, indent=1)
    with open(os.path.join(RES, 'verify_kernel5_base.txt'), 'w') as fh:
        for st, nm in log: fh.write(f'{st}  {nm}\n')
        fh.write(json.dumps(out) + '\n')
        fh.write('ALL CHECKS PASSED\n' if fails == 0 else f'{fails} FAILURES\n')
    print('ALL CHECKS PASSED' if fails == 0 else f'{fails} FAILURES')
    print(out)

if __name__ == '__main__':
    main()
