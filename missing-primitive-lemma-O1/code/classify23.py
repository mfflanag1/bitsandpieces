"""Classification completeness test at m=5: enumerate ALL functions with
natsize <= 8 and DTsize = 23 (the exact cap), and NPN-classify them.

Prediction (refined pair-rigidity conjecture): only staircase St_4 and
xor-lifts of the m=4 even-extremals (g xor z for g in {St_3, MAJ3 xor x}),
to the extent those fit in natsize 8.

Coverage: DTsize(f) = 23 with essential top requires cofactor DT-sum >= 22:
shapes (natsize <= 7 each, DTs=14 impossible below natsize 8 by F3):
(15, >=7), (13, >=9), (12, >=10), (11, >=11). Inessential-top f reduce to
4-var functions (DTsize <= 15 < 23) - none.
"""
import json, os, itertools
import numpy as np
import worldB as WB
from frontier5 import all_dts4, node_sets

RES = WB.RES

def npn_canon5(tt):
    best = tt
    M = (1 << 32) - 1
    for perm in itertools.permutations(range(5)):
        for flips in range(32):
            t = 0
            for x in range(32):
                y = 0
                for i in range(5):
                    if ((x >> i) & 1) ^ ((flips >> i) & 1):
                        y |= (1 << perm[i])
                t |= (((tt >> y) & 1) << x)
            best = min(best, t, t ^ M)
    return best

def main():
    dts = all_dts4()
    ns = node_sets()[4]
    buckets = {}
    for t in range(65536):
        buckets.setdefault(int(dts[t]), {}).setdefault(len(ns[t]), []).append(t)
    def pool(d, cmax):
        return [t for c, v in buckets.get(d, {}).items() if c <= cmax for t in v]

    found = {}
    shapes = [(15, range(7, 16)), (13, range(9, 16)),
              (12, range(10, 16)), (11, range(11, 16))]
    npairs = 0
    for d0, d1r in shapes:
        P0 = pool(d0, 7)
        for d1 in d1r:
            if d1 == 14: continue
            P1 = pool(d1, 7)
            for g0 in P0:
                N0 = ns[g0]
                for g1 in P1:
                    if g0 == g1: continue
                    if len(N0 | ns[g1]) <= 7:
                        npairs += 1
                        tt = g0 | (g1 << 16)
                        arr = np.array([(tt >> x) & 1 for x in range(32)],
                                       dtype=np.uint8)
                        if int(WB.dtsize(arr)) == 23:
                            found[tt] = (d0, d1)
    print(f'union-passing pairs (sum>=22): {npairs}; DTs=23 functions: {len(found)}')

    classes = {}
    for tt in found:
        classes.setdefault(npn_canon5(tt), []).append(tt)
    print(f'NPN classes: {len(classes)}')

    # predicted witnesses
    par4, par3e = 0x6996, 0x96 | (0x96 << 8)
    st4 = par4 | (par3e << 16)                       # z ? par3 : par4
    st3 = 0x96 | (0x66 << 8)                          # 4-var staircase
    majx = 0x17E8                                     # MAJ3 xor x4 (canon rep)
    lift_st3 = st3 | ((st3 ^ 0xFFFF) << 16)           # (St_3) xor z
    lift_majx = majx | ((majx ^ 0xFFFF) << 16)        # (MAJ3 xor x) xor z
    names = {'St_4': st4, 'lift(St_3)': lift_st3, 'lift(MAJ3^x)': lift_majx}
    id2name = {}
    for nm, tt in names.items():
        arr = np.array([(tt >> x) & 1 for x in range(32)], dtype=np.uint8)
        d = int(WB.dtsize(arr))
        c = npn_canon5(tt)
        id2name[c] = nm
        print(f'{nm}: DTs={d} canon={hex(c)} among_found={c in classes}')
    out = dict(n_pairs=npairs, n_functions=len(found), n_classes=len(classes),
               class_reps={hex(c): dict(size=len(v),
                                        identified=id2name.get(c, 'UNKNOWN'))
                           for c, v in classes.items()})
    print(json.dumps(out['class_reps'], indent=1))
    with open(os.path.join(RES, 'classify23.json'), 'w') as fh:
        json.dump(out, fh, indent=1)

if __name__ == '__main__':
    main()
