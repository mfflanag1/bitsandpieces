"""Exhaustive test at n=4: is glue = DTsize/ROBDD_bestorder monotone
non-increasing under single-variable restriction?

Coverage argument: glue and restriction commute with NPN transformations
(variable permutation, input negation, output negation leave DTsize and
best-order ROBDD size invariant, and map restrictions to restrictions), so
sweeping one representative per NPN class covers all 65536 functions exactly.
Best-order ROBDD is exact here: all 24 orders at n=4, all 6 orders at n=3.
"""
import numpy as np, json, os, itertools

RES = os.path.join(os.path.dirname(__file__), '..', 'results')

# ---------- n=3 tables ----------
def dtsize_table(nvars):
    memo = {}
    def go(tt, m):
        key = (tt, m)
        if key in memo: return memo[key]
        full = (1 << (1 << m)) - 1
        if tt in (0, full): memo[key] = 0; return 0
        best = None
        for i in range(m):
            los = [x for x in range(1 << m) if not ((x >> i) & 1)]
            his = [x for x in range(1 << m) if ((x >> i) & 1)]
            lo = sum((((tt >> x) & 1) << j) for j, x in enumerate(los))
            hi = sum((((tt >> x) & 1) << j) for j, x in enumerate(his))
            s = 1 + go(lo, m - 1) + go(hi, m - 1)
            if best is None or s < best: best = s
        memo[key] = best; return best
    return [go(t, nvars) for t in range(1 << (1 << nvars))]

def robdd_int(tt, m, order):
    """ROBDD size for m-var function given as int, order[0] tested first."""
    # build permuted value list: index bits (m-1-j) <- var order[j]
    vals = []
    for newx in range(1 << m):
        x = 0
        for j, v in enumerate(order):
            if (newx >> (m - 1 - j)) & 1: x |= (1 << v)
        vals.append((tt >> x) & 1)
    memo, cnt = {}, [0]
    def node(lo_hi):
        t = tuple(lo_hi)
        if t in memo: return memo[t]
        if all(v == t[0] for v in t):
            memo[t] = ('T', t[0]); return memo[t]
        h = len(t) // 2
        lo, hi = node(t[:h]), node(t[h:])
        if lo == hi: memo[t] = lo; return lo
        cnt[0] += 1
        memo[t] = ('N', cnt[0]); return memo[t]
    node(vals)
    return cnt[0]

def bdd_best(tt, m):
    return min(robdd_int(tt, m, list(o)) for o in itertools.permutations(range(m)))

def split4(tt, i, b):
    xs = [x for x in range(16) if ((x >> i) & 1) == b]
    return sum((((tt >> x) & 1) << j) for j, x in enumerate(xs))

def npn_reps():
    """One representative per NPN class of 4-var functions (vectorized)."""
    N = 1 << 16
    tts = np.arange(N, dtype=np.uint32)
    M = ((tts[:, None] >> np.arange(16)[None, :]) & 1).astype(np.uint8)  # (N,16)
    pw = (1 << np.arange(16)).astype(np.uint32)
    canon = tts.copy()
    for perm in itertools.permutations(range(4)):
        for flips in range(16):
            idxmap = np.empty(16, dtype=np.int64)
            for x in range(16):
                # source index: apply flips then permutation to bits of x
                y = 0
                for i in range(4):
                    bitv = ((x >> i) & 1) ^ ((flips >> i) & 1)
                    if bitv: y |= (1 << perm[i])
                idxmap[x] = y
            t = (M[:, idxmap] * pw[None, :]).sum(1).astype(np.uint32)
            canon = np.minimum(canon, t)
            canon = np.minimum(canon, (t ^ 0xFFFF).astype(np.uint32))
    reps = np.unique(canon)
    return reps

def main():
    ds3 = dtsize_table(3)
    ds4 = dtsize_table(4)
    bdd3 = [bdd_best(t, 3) for t in range(256)]
    reps = npn_reps()
    print(f'{len(reps)} NPN classes')
    increases, max_glue4 = [], (0, None)
    for tt in map(int, reps):
        if tt in (0, 0xFFFF): continue
        b4 = bdd_best(tt, 4)
        g4 = ds4[tt] / max(b4, 1)
        if g4 > max_glue4[0]: max_glue4 = (g4, tt)
        for i in range(4):
            for b in (0, 1):
                sub = split4(tt, i, b)
                if sub in (0, 255): continue
                g3 = ds3[sub] / max(bdd3[sub], 1)
                if g3 > g4 + 1e-12:
                    increases.append(dict(f=tt, var=i, bit=b,
                                          glue_before=round(g4, 4),
                                          glue_after=round(g3, 4)))
    increases.sort(key=lambda r: r['glue_before'] - r['glue_after'])
    out = dict(n_classes=int(len(reps)),
               n_increase_instances=len(increases),
               strongest=increases[:5],
               max_glue4=dict(glue=round(max_glue4[0], 3), f=max_glue4[1]))
    with open(os.path.join(RES, 'counterexample4.json'), 'w') as fh:
        json.dump(out, fh, indent=1)
    print(json.dumps(out, indent=1))

if __name__ == '__main__':
    main()
