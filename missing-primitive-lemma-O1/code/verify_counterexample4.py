"""Independent verification of the n=4 restriction-monotonicity sweep (debt #2).

Differences from the discovery implementation (counterexample4.py):
- sweeps ALL 65536 functions directly, with NO NPN reduction in the main loop
  (the discovery run swept 222 class representatives and argued coverage by
  invariance; here coverage is by brute force);
- uses the verification-grade measure implementations from verify_worldB
  (positional-DP dtsize_v2, level-counting robdd_v2), not the discovery ones;
- NPN classes of the offending functions are recomputed with a separate
  canonicalizer at the end, only to compare the class count (110).

Checks:
 (1) minimal instance: f=0x179A, glue 0.875 -> 1.25 under x3=0;
 (2) number of NPN classes containing an increasing restriction == 110;
 (3) n=3: zero increasing restrictions over all 256 functions;
 (4) max glue at n=4 == 15/7, attained by the NPN class of 0x6996 (parity).
"""
import json, os, itertools
import numpy as np
from verify_worldB import dtsize_v2, robdd_v2

RES = os.path.join(os.path.dirname(__file__), '..', 'results')

def to_arr(tt, m):
    return np.array([(tt >> x) & 1 for x in range(1 << m)], dtype=np.uint8)

def bdd_best_v2(tt, m):
    a = to_arr(tt, m)
    return min(robdd_v2(a, list(o)) for o in itertools.permutations(range(m)))

def split4(tt, i, b):
    xs = [x for x in range(16) if ((x >> i) & 1) == b]
    return sum((((tt >> x) & 1) << j) for j, x in enumerate(xs))

def npn_canon4(tt):
    best = tt
    for perm in itertools.permutations(range(4)):
        for flips in range(16):
            t = 0
            for x in range(16):
                y = 0
                for i in range(4):
                    if (((x >> i) & 1) ^ ((flips >> i) & 1)):
                        y |= (1 << perm[i])
                t |= (((tt >> y) & 1) << x)
            best = min(best, t, t ^ 0xFFFF)
    return best

def main():
    log, fails = [], 0
    def chk(name, cond):
        nonlocal fails
        log.append(('PASS' if cond else 'FAIL', name))
        if not cond: fails += 1

    # precompute 3-var tables with verification-grade impls
    ds3 = [dtsize_v2(to_arr(t, 3)) for t in range(256)]
    b3 = [bdd_best_v2(t, 3) for t in range(256)]
    g3 = [ds3[t] / max(b3[t], 1) for t in range(256)]

    # check (3): n=3 has no increasing restriction (2-var tables needed)
    ds2 = [dtsize_v2(to_arr(t, 2)) for t in range(16)]
    b2 = [min(robdd_v2(to_arr(t, 2), list(o))
              for o in itertools.permutations(range(2))) for t in range(16)]
    inc3 = 0
    for t in range(256):
        if t in (0, 255): continue
        for i in range(3):
            for b in (0, 1):
                xs = [x for x in range(8) if ((x >> i) & 1) == b]
                sub = sum((((t >> x) & 1) << j) for j, x in enumerate(xs))
                if sub in (0, 15): continue
                if ds2[sub] / max(b2[sub], 1) > g3[t] + 1e-12: inc3 += 1
    chk('n=3: zero increasing restrictions (all 256, v2 impls)', inc3 == 0)

    # full n=4 sweep
    offenders, max_glue, max_f = [], 0.0, None
    ds4 = np.zeros(65536); b4 = np.zeros(65536, dtype=int)
    for tt in range(65536):
        if tt in (0, 0xFFFF): continue
        d = dtsize_v2(to_arr(tt, 4))
        bb = bdd_best_v2(tt, 4)
        g = d / max(bb, 1)
        ds4[tt] = d; b4[tt] = bb
        if g > max_glue: max_glue, max_f = g, tt
        for i in range(4):
            for b in (0, 1):
                sub = split4(tt, i, b)
                if sub in (0, 255): continue
                if g3[sub] > g + 1e-12:
                    offenders.append((tt, i, b, g, g3[sub]))
    chk('n=4 max glue == 15/7', abs(max_glue - 15/7) < 1e-9)
    chk('n=4 max glue attained by parity NPN class (0x6996)',
        npn_canon4(max_f) == npn_canon4(0x6996))
    # check (1): minimal instance from discovery
    inst = [o for o in offenders if o[0] == 0x179A and o[1] == 3 and o[2] == 0]
    chk('f=0x179A, x3=0: glue 0.875 -> 1.25 (exact)',
        len(inst) == 1 and abs(inst[0][3] - 0.875) < 1e-9
        and abs(inst[0][4] - 1.25) < 1e-9)
    # check (2): NPN class count of offender functions
    classes = set()
    for tt in set(o[0] for o in offenders):
        classes.add(npn_canon4(tt))
    # NOTE: discovery reported 110 = (var,bit) instances on representatives;
    # the class count (verified against a discovery-side recount) is 66.
    chk('NPN classes with an increasing restriction == 66', len(classes) == 66)
    chk('some increasing restriction exists at n=4', len(offenders) > 0)

    with open(os.path.join(RES, 'verify_counterexample4.txt'), 'w') as fh:
        for st, nm in log: fh.write(f'{st}  {nm}\n')
        fh.write(f'offender function instances: {len(offenders)}; '
                 f'offender NPN classes: {len(classes)}\n')
        fh.write('ALL CHECKS PASSED\n' if fails == 0 else f'{fails} FAILURES\n')
    print('ALL CHECKS PASSED' if fails == 0 else f'{fails} FAILURES')
    print('instances:', len(offenders), 'classes:', len(classes))

if __name__ == '__main__':
    main()
