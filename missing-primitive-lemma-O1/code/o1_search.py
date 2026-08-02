"""Lemma O1 attack: is parity the unique glue maximizer?

Components:
1. Exact (DTsize, BDD*) Pareto frontier at n=4 over all 65536 functions
   (exact best-order BDD, all 24 orders): for each BDD* value B, the max
   DTsize and max ratio. Tests whether the dangerous combos (e.g.,
   DTsize=2^n-2 with BDD*=2n-2, which would beat parity) are realized.
2. Targeted n=5 counterexample hunt in the near-parity regime: by Lemma A
   (SURVIVING_PRIMITIVE), DTsize = 2^n-1 forces f = parity up to affine
   offset, and high DTsize forces few monochromatic edges, i.e., f close to
   parity; so competitors live near parity. Enumerate f = parity XOR 1_S for
   all |S| <= 4 (exact DTsize; BDD screened with 12 orders, exact 120-order
   BDD* for anything within 90% of parity's ratio).
3. Hill-climbing falsification search at n=5 from random starts (ratio
   objective, 12-order BDD screen, exact confirm of any putative beat).
4. n=6 near-parity scan |S| <= 3 with 24 sampled orders (sampled BDD >= BDD*
   so reported ratio is a LOWER bound on true ratio: can only miss
   counterexamples, never fabricate them).
Parity targets: n=4: 15/7 = 2.1429; n=5: 31/9 = 3.4444; n=6: 63/11 = 5.7273.
"""
import numpy as np, itertools, json, os, random
import worldB as WB

RES = WB.RES

def to_arr(tt, m):
    return np.array([(tt >> x) & 1 for x in range(1 << m)], dtype=np.uint8)

def bdd_orders(arr, orders):
    return min(WB.robdd_size(arr, list(o)) for o in orders)

def parity_arr(m):
    return WB.parity(m)

def frontier_n4():
    orders = list(itertools.permutations(range(4)))
    front = {}
    for tt in range(65536):
        if tt in (0, 0xFFFF): continue
        a = to_arr(tt, 4)
        d = WB.dtsize(a)
        b = bdd_orders(a, orders)
        cur = front.get(b)
        if cur is None or d > cur[0]:
            front[b] = (d, tt)
    rows = []
    for b in sorted(front):
        d, tt = front[b]
        rows.append(dict(bdd=b, max_dtsize=d, ratio=round(d / b, 4), f=tt))
    return rows

def near_parity_scan(m, max_s, screen_orders, exact_orders, target):
    par = parity_arr(m)
    N = 1 << m
    best = []
    hits = []
    combos = []
    for s in range(1, max_s + 1):
        combos.extend(itertools.combinations(range(N), s))
    for S in combos:
        a = par.copy()
        for x in S: a[x] ^= 1
        d = WB.dtsize(a)
        b_scr = bdd_orders(a, screen_orders)
        r_scr = d / b_scr
        best.append((r_scr, d, b_scr, S))
        if r_scr > 0.9 * target:
            b_ex = bdd_orders(a, exact_orders) if exact_orders else b_scr
            r = d / b_ex
            hits.append(dict(S=list(S), dtsize=d, bdd=b_ex, ratio=round(r, 4),
                             beats_parity=bool(r > target + 1e-12)))
    best.sort(reverse=True)
    return best[:5], hits

def hill_climb(m, restarts, steps, screen_orders, exact_orders, target, seed=0):
    rng = random.Random(seed)
    N = 1 << m
    overall = (0, None)
    beats = []
    for r in range(restarts):
        a = np.array([rng.randint(0, 1) for _ in range(N)], dtype=np.uint8)
        cur = WB.dtsize(a) / bdd_orders(a, screen_orders)
        for _ in range(steps):
            improved = False
            idxs = list(range(N)); rng.shuffle(idxs)
            for x in idxs:
                a[x] ^= 1
                if a.min() == a.max(): a[x] ^= 1; continue
                v = WB.dtsize(a) / bdd_orders(a, screen_orders)
                if v > cur:
                    cur = v; improved = True; break
                a[x] ^= 1
            if not improved: break
        if cur > overall[0]: overall = (cur, a.copy())
        if cur > target + 1e-12:
            b_ex = bdd_orders(a, exact_orders) if exact_orders else None
            d = WB.dtsize(a)
            r = d / b_ex if b_ex else cur
            if r > target + 1e-12:
                beats.append(dict(dtsize=int(d), bdd=int(b_ex),
                                  ratio=round(r, 4), tt=a.tolist()))
    return round(overall[0], 4), beats

def sample_orders(m, k, seed=1):
    rng = np.random.default_rng(seed)
    base = [list(range(m)), list(range(m))[::-1]]
    while len(base) < k:
        base.append(list(rng.permutation(m)))
    return base

def main():
    out = {}
    print('n=4 exact Pareto frontier (BDD* -> max DTsize):')
    rows = frontier_n4()
    for r in rows: print(' ', r)
    out['frontier_n4'] = rows
    out['parity_targets'] = {'4': 15/7, '5': 31/9, '6': 63/11}

    print('n=5 near-parity scan |S|<=4 ...')
    all120 = list(itertools.permutations(range(5)))
    scr12 = sample_orders(5, 12)
    top, hits = near_parity_scan(5, 4, scr12, all120, 31/9)
    print('  top screened ratios:', [(round(t[0],3), t[1], t[2]) for t in top])
    print('  exact-confirmed candidates >0.9*target:', hits)
    out['n5_near_parity_top'] = [dict(ratio_screen=round(t[0],4), dtsize=int(t[1]),
                                      bdd_screen=int(t[2]), S=list(t[3])) for t in top]
    out['n5_near_parity_hits'] = hits

    print('n=5 hill climb ...')
    best5, beats5 = hill_climb(5, 25, 100, scr12, all120, 31/9)
    print('  best ratio found:', best5, 'beats:', beats5)
    out['n5_hillclimb_best'] = best5
    out['n5_hillclimb_beats'] = beats5

    print('n=6 near-parity scan |S|<=3 (24 sampled orders; ratio is a lower bound) ...')
    scr24 = sample_orders(6, 24)
    top6, hits6 = near_parity_scan(6, 3, scr24, None, 63/11)
    print('  top:', [(round(t[0],3), t[1], t[2]) for t in top6])
    print('  candidates:', hits6)
    out['n6_near_parity_top'] = [dict(ratio_lb=round(t[0],4), dtsize=int(t[1]),
                                      bdd_ub=int(t[2]), S=list(t[3])) for t in top6]
    out['n6_near_parity_hits'] = hits6

    with open(os.path.join(RES, 'o1_search.json'), 'w') as fh:
        json.dump(out, fh, indent=1)

if __name__ == '__main__':
    main()
