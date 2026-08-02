"""Exact caps cap5(7), cap5(8): max DTsize over 5-variable functions f with
natsize(f) <= 7 resp. 8 (natural-order OBDD node count; covers BDD* <= c up
to variable permutation, under which DTsize is invariant).

Method (proved coverage):
- A 5-var f with essential top variable splits into 4-var cofactors (g0, g1),
  g0 != g1, natsize(f) = 1 + |N(g0) u N(g1)|. DTsize(f) <= 1 + DTs(g0) +
  DTs(g1), so DTsize(f) >= T forces DTs(g0) + DTs(g1) >= T - 1.
- f with inessential top variable reduces to a 4-var function: DTsize <= 15.
- Verified n=4 facts (kernel5_base): natsize <= 4/5/6 => DTsize <= 6/7/11;
  DTsize = 14 => BDD* = 8 (so natsize >= 8); DTsize = 15 only +-parity4
  (natsize 7).
Hence:
- cap5(7) >= 23 would need pairs with union <= 6, DTs-sum >= 22: only
  (11, 11) pairs with both natsize <= 6.
- cap5(8) >= 26 would need pairs with union <= 7, DTs-sum >= 25: pairs
  (15, >=10), (13, >=12), (12, 13) with natsize <= 7 (DTs=14 impossible at
  natsize <= 7).
We enumerate exactly those pairs, assemble each candidate f, and compute its
exact DTsize. All 4-var DTsize/natsize values are recomputed here from
scratch (worldB.dtsize discovery-grade; natsize by node-set DP).
"""
import json, os, itertools
import numpy as np
import worldB as WB

RES = WB.RES

def all_dts4():
    dts = np.zeros(65536, dtype=np.int32)
    for t in range(65536):
        arr = np.array([(t >> x) & 1 for x in range(16)], dtype=np.uint8)
        dts[t] = WB.dtsize(arr)
    return dts

def node_sets():
    """nodes[m][tt] as frozensets of (m_remaining, tt), for m = 1..4."""
    nodes = {0: {0: frozenset(), 1: frozenset()}}
    for m in range(1, 5):
        half = 1 << (m - 1)
        mask = (1 << half) - 1
        cur = {}
        for t in range(1 << (1 << m)):
            lo, hi = t & mask, t >> half
            if lo == hi:
                cur[t] = nodes[m - 1][lo]
            else:
                cur[t] = frozenset([(m, t)]) | nodes[m - 1][lo] | nodes[m - 1][hi]
        nodes[m] = cur
    return nodes

def main():
    print('computing 4-var DTsize table...', flush=True)
    dts = all_dts4()
    print('computing 4-var node sets...', flush=True)
    ns = node_sets()[4]
    natsize = {t: len(ns[t]) for t in range(65536)}

    # sanity anchors
    par4 = 0x6996
    assert dts[par4] == 15 and natsize[par4] == 7
    assert natsize[0x0000] == 0 and dts[0] == 0

    buckets = {}
    for t in range(65536):
        buckets.setdefault((int(dts[t]), natsize[t]), []).append(t)
    def pool(dmin, dmax, cmax):
        out = []
        for (d, c), v in buckets.items():
            if dmin <= d <= dmax and c <= cmax: out.extend(v)
        return out

    def exact_dts5(g0, g1):
        tt = g0 | (g1 << 16)
        arr = np.array([(tt >> x) & 1 for x in range(32)], dtype=np.uint8)
        return int(WB.dtsize(arr)), tt

    results = {}
    # ---- cap5(7): pairs (11, 11), both natsize <= 6, union <= 6 ----
    A = pool(11, 11, 6)
    print(f'cap5(7): |bucket DTs=11, natsize<=6| = {len(A)}', flush=True)
    best7, wit7, checked7 = 22, None, 0
    for i, g0 in enumerate(A):
        N0 = ns[g0]
        for g1 in A:
            if g1 == g0: continue
            if len(N0 | ns[g1]) <= 6:
                checked7 += 1
                d5, tt = exact_dts5(g0, g1)
                if d5 > best7: best7, wit7 = d5, tt
    results['cap5_7'] = dict(bucket=len(A), pairs_checked=checked7,
                             max_dts_found=best7 if wit7 else None,
                             cap=max(best7 if wit7 else 0, 22),
                             note='cap5(7) <= 22 iff no pair beats 22; '
                                  'baseline 22 not necessarily achieved')
    print(f"cap5(7): pairs with union<=6: {checked7}; "
          f"max DTs found: {best7 if wit7 else '<=22 (no qualifying pair)'}",
          flush=True)

    # ---- cap5(8): pairs (15,>=10), (13,>=12), (12,13), natsize <= 7, union <= 7
    hi15 = pool(15, 15, 7)          # +-parity4
    p10 = pool(10, 15, 7)
    p12 = pool(12, 15, 7)
    p13 = pool(13, 15, 7)
    b13 = pool(13, 13, 7)
    b12 = pool(12, 12, 7)
    print(f'cap5(8) buckets: |15|={len(hi15)} |>=10|={len(p10)} '
          f'|13|={len(b13)} |12|={len(b12)}', flush=True)
    best8, wit8, checked8 = 25, None, 0
    def try_pair(g0, g1):
        nonlocal best8, wit8, checked8
        if g0 == g1: return
        if len(ns[g0] | ns[g1]) <= 7:
            checked8 += 1
            d5, tt = exact_dts5(g0, g1)
            if d5 > best8: best8, wit8 = d5, tt
    for g0 in hi15:
        for g1 in p10: try_pair(g0, g1)
    for g0 in b13:
        for g1 in p12: try_pair(g0, g1)
    for g0 in b12:
        for g1 in b13: try_pair(g0, g1)
    results['cap5_8'] = dict(pairs_checked=checked8,
                             max_dts_found=best8 if wit8 else None,
                             cap_statement=('cap5(8) <= 25' if wit8 is None
                                            else f'cap5(8) = {best8}'),
                             witness=wit8)
    print(f"cap5(8): qualifying pairs: {checked8}; "
          f"max DTs found: {best8 if wit8 else '<=25 (no qualifying pair)'}",
          flush=True)

    # kernel(6) verdict for the open cases
    c7 = best7 if wit7 else 22
    c8 = best8 if wit8 else 25
    verdict = dict(
        Bstar6='CLOSED (cap5(5)<=13: 1+26=27 < 35)',
        Bstar7='CLOSED (cap5(6)<=15: 1+30=31 < 41)',
        Bstar8=f'{"CLOSED" if 1+2*c7 < 46 else "OPEN"} (1+2*cap5(7)={1+2*c7} vs 46)',
        Bstar9=f'{"CLOSED" if 1+2*c8 < 52 else "OPEN"} (1+2*cap5(8)={1+2*c8} vs 52)',
        Bstar10='CLOSED (previous round: union-forcing + 1-defect + 2-defect rigidity)')
    results['kernel6_verdict'] = verdict
    print(json.dumps(verdict, indent=1))
    with open(os.path.join(RES, 'frontier5.json'), 'w') as fh:
        json.dump(results, fh, indent=1)

if __name__ == '__main__':
    main()
