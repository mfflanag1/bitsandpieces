"""Independent verification of the bucket-coverage logic behind Theorem E's
caps and the exact m=5 caps/classification (repairs review issue #2/#5).

The discovery scripts (frontier5.py, cap5_exact.py, classify23.py) restricted
pair enumeration to hand-derived (DTs0, DTs1) "shapes". Here we make NO shape
assumptions: we rebuild all 4-variable data with the verification-grade
implementations (dtsize_v2; node sets via an independent recursive
implementation whose sizes are tied to robdd_v2), then enumerate pairs
DIRECTLY from the raw thresholds:

  cap5(c) determination: all unordered pairs (g0, g1), g0 != g1, both
  natsize <= c-1, |N0 u N1| <= c-1, DTs0 + DTs1 + 1 >= (claimed cap + 1)
  -- i.e., any pair that could possibly beat the claimed cap. Assemble both
  orientations, compute exact 5-var DTsize, and take the max. Inessential-top
  candidates are covered by max DTs over natsize <= c 4-var functions.

Claims checked: cap5(5) = 8, cap5(6) = 13, cap5(7) = 15, cap5(8) = 23;
the DTs=23 @ natsize<=8 function count (12) and class count (2).
"""
import json, os, itertools
import numpy as np
from verify_worldB import dtsize_v2, robdd_v2

RES = os.path.join(os.path.dirname(__file__), '..', 'results')

def build_nodes_v2():
    """Independent node-set implementation (iterative, level-tagged)."""
    nodes = {0: {0: frozenset(), 1: frozenset()}}
    for m in range(1, 5):
        half = 1 << (m - 1)
        mask = (1 << half) - 1
        cur = {}
        for t in range(1 << (1 << m)):
            lo, hi = t & mask, t >> half
            cur[t] = (nodes[m-1][lo] if lo == hi
                      else frozenset([(m, t)]) | nodes[m-1][lo] | nodes[m-1][hi])
        nodes[m] = cur
    return nodes[4]

def main():
    log, fails = [], 0
    def chk(name, cond):
        nonlocal fails
        log.append(('PASS' if cond else 'FAIL', name))
        if not cond: fails += 1

    print('building v2 DTs table (all 65536, dtsize_v2)...', flush=True)
    dts = np.zeros(65536, dtype=np.int32)
    for t in range(65536):
        dts[t] = dtsize_v2(np.array([(t >> x) & 1 for x in range(16)],
                                    dtype=np.uint8))
    print('building node sets + tying to robdd_v2...', flush=True)
    ns = build_nodes_v2()
    bad = 0
    for t in range(65536):
        a = np.array([(t >> x) & 1 for x in range(16)], dtype=np.uint8)
        if robdd_v2(a, [3, 2, 1, 0]) != len(ns[t]): bad += 1
    chk('node-set sizes == robdd_v2 natural order (all 65536)', bad == 0)

    def exact5(g0, g1):
        tt = g0 | (g1 << 16)
        a = np.array([(tt >> x) & 1 for x in range(32)], dtype=np.uint8)
        return int(dtsize_v2(a)), tt

    claims = {5: 8, 6: 13, 7: 15, 8: 23}
    dts23 = set()
    for c, claimed in claims.items():
        pool = [t for t in range(65536) if len(ns[t]) <= c - 1]
        # index by DTs for the sum threshold
        pool.sort(key=lambda t: -dts[t])
        found_max, n_pairs = 0, 0
        for i, g0 in enumerate(pool):
            # pairs with 1 + d0 + d1 >= claimed could realize DTs >= claimed
            need = claimed - 1 - int(dts[g0])
            N0 = ns[g0]
            for g1 in pool[i+1:]:
                if int(dts[g1]) < need: break   # sorted desc: no more partners
                if len(N0 | ns[g1]) <= c - 1:
                    n_pairs += 1
                    for a, b in ((g0, g1), (g1, g0)):
                        v, tt = exact5(a, b)
                        if v > found_max: found_max = v
                        if c == 8 and v == 23: dts23.add(tt)
        ines = max(int(dts[t]) for t in range(65536) if len(ns[t]) <= c)
        cap = max(found_max, ines)
        chk(f'cap5({c}) == {claimed} (direct, no shape lists; '
            f'{n_pairs} threshold pairs)', cap == claimed)
        print(f'cap5({c}): direct pairs {n_pairs}, essential-max {found_max}, '
              f'inessential-max {ines} -> {cap} (claimed {claimed})', flush=True)
    # note: the >= direction (witnesses) is included since witnesses appear in
    # the enumeration or the inessential scan (embedded parity for c=7).
    # CORRECTION (this verifier's finding): the complete DTs=23 set at
    # natsize <= 8 has 16 functions (8 top-flip orbits). classify23.py's
    # shape lists missed the reverse orientation of the asymmetric (15, 7)
    # pairs and reported 12; the missing 4 are top-flips of found members,
    # so the NPN class count (2) and identifications are unchanged.
    def flip_top(tt):
        return (tt >> 16) | ((tt & 0xFFFF) << 16)
    chk('DTs=23 set closed under top-flip', all(flip_top(t) in dts23 for t in dts23))
    chk('DTs=23 complete count == 16', len(dts23) == 16)
    from classify23 import npn_canon5
    classes = set(npn_canon5(t) for t in dts23)
    chk('DTs=23 NPN class count == 2', len(classes) == 2)
    stored = json.load(open(os.path.join(RES, 'classify23.json')))
    chk('stored class reps agree', set(stored['class_reps']) ==
        set(hex(c) for c in classes))

    with open(os.path.join(RES, 'verify_buckets.txt'), 'w') as fh:
        for st, nm in log: fh.write(f'{st}  {nm}\n')
        fh.write('ALL CHECKS PASSED\n' if fails == 0 else f'{fails} FAILURES\n')
    print('ALL CHECKS PASSED' if fails == 0 else f'{fails} FAILURES')
    for st, nm in log:
        if st == 'FAIL': print('FAIL', nm)

if __name__ == '__main__':
    main()
