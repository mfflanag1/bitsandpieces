"""Two-defect parity facts (generator + independent verification).

Computes, for m in {4, 5} and every Hamming distance d = 1..m, the exact
DTsize and exact best-order OBDD size of  f = parity_m XOR 1_{{0, e_1+...+e_d}}
(two flipped truth-table entries at distance d; by the affine symmetries of
the construction this covers all two-defect configurations up to NPN).

Discovery implementations: worldB.dtsize / worldB.robdd_size.
Verification implementations: verify_worldB.dtsize_v2 / robdd_v2.
Both sweep ALL m! variable orders, independently. The script fails loudly on
any disagreement, then writes results/two_defect.json and a PASS/FAIL log.

Load-bearing use (ledger L-48): kernel(6) Case B* = 10 needs every m = 5
two-defect BDD* to be >= 10.
"""
import itertools, json, os
import numpy as np
import worldB as WB
from verify_worldB import dtsize_v2, robdd_v2

RES = WB.RES

def two_defect(m, d):
    f = WB.parity(m).copy()
    f[0] ^= 1
    f[(1 << d) - 1] ^= 1
    return f

def main():
    out, log, fails = {}, [], 0
    for m in (4, 5):
        orders = [list(o) for o in itertools.permutations(range(m))]
        rows = {}
        for d in range(1, m + 1):
            f = two_defect(m, d)
            dts_a = int(WB.dtsize(f))
            dts_b = int(dtsize_v2(f))
            bdd_a = min(int(WB.robdd_size(f, o)) for o in orders)
            bdd_b = min(int(robdd_v2(f, o)) for o in orders)
            ok = (dts_a == dts_b) and (bdd_a == bdd_b)
            log.append(('PASS' if ok else 'FAIL',
                        f'm={m} d={d}: dts {dts_a}/{dts_b} bdd* {bdd_a}/{bdd_b}'))
            if not ok: fails += 1
            rows[f'd={d}'] = dict(dtsize=dts_a, bdd_star=bdd_a,
                                  ratio=round(dts_a / bdd_a, 3))
        out[f'm={m}'] = rows
    kernel6_fact = all(v['bdd_star'] >= 10 for v in out['m=5'].values())
    log.append(('PASS' if kernel6_fact else 'FAIL',
                'kernel(6) load-bearing fact: all m=5 two-defect BDD* >= 10'))
    if not kernel6_fact: fails += 1
    # Proposition-B anchor: the one-defect value 3m-4 for comparison
    for m in (4, 5):
        f = WB.parity(m).copy(); f[0] ^= 1
        orders = [list(o) for o in itertools.permutations(range(m))]
        b = min(int(robdd_v2(f, o)) for o in orders)
        ok = (b == 3 * m - 4)
        log.append(('PASS' if ok else 'FAIL', f'Prop B anchor m={m}: BDD*={b} == {3*m-4}'))
        if not ok: fails += 1
    with open(os.path.join(RES, 'two_defect.json'), 'w') as fh:
        json.dump(out, fh, indent=1)
    with open(os.path.join(RES, 'verify_two_defect.txt'), 'w') as fh:
        for st, nm in log: fh.write(f'{st}  {nm}\n')
        fh.write('ALL CHECKS PASSED\n' if fails == 0 else f'{fails} FAILURES\n')
    print('ALL CHECKS PASSED' if fails == 0 else f'{fails} FAILURES')
    print(json.dumps(out, indent=1))

if __name__ == '__main__':
    main()
