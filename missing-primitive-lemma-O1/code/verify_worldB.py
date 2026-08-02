"""World B VERIFICATION implementation — independent algorithms, no code shared
with worldB.py except the function zoo constructors (verified separately against
closed forms).

Independent methods:
- dtsize_v2: positional dynamic programming over (fixed-mask, fixed-values)
  subcube keys, evaluating the function by direct index enumeration. No
  content-based merging (different memo structure than discovery).
- robdd_v2: Sieling–Wegener level counting: node count at level j equals the
  number of distinct subfunctions obtained by fixing the first j order
  variables that essentially depend on their next variable. Non-recursive.
- Closed-form anchors: parity_m (dtsize = 2^m - 1, robdd natural order = 2m-1),
  AND_m (dtsize = m, robdd = m), constants (0), single literal (1 node robdd,
  dtsize 1).
"""
import numpy as np, json, os, sys
import worldB as W  # zoo constructors only; measures recomputed independently

def dtsize_v2(arr):
    m = arr.size.bit_length() - 1
    a = np.arange(2**m)
    memo = {}
    def rec(mask, vals):
        key = (mask, vals)
        if key in memo: return memo[key]
        sel = (a & mask) == vals
        vv = arr[sel]
        if vv.min() == vv.max():
            memo[key] = 0; return 0
        best = None
        for i in range(m):
            b = 1 << i
            if mask & b: continue
            s = rec(mask | b, vals) + rec(mask | b, vals | b) + 1
            if best is None or s < best: best = s
        memo[key] = best; return best
    return rec(0, 0)

def robdd_v2(arr, order):
    m = arr.size.bit_length() - 1
    # permute so order[0] is MSB (same convention as discovery, code independent)
    a = np.arange(2**m)
    newpos = np.zeros(2**m, dtype=np.int64)
    for j, v in enumerate(order):
        newpos |= (((a >> v) & 1) << (m - 1 - j))
    p = np.empty(2**m, dtype=arr.dtype); p[newpos] = arr
    total = 0
    for lvl in range(m):  # lvl = number of fixed top vars; slice length 2^(m-lvl)
        L = 2 ** (m - lvl)
        rows = p.reshape(-1, L)
        seen = set()
        for r in rows:
            h = L // 2
            if not np.array_equal(r[:h], r[h:]):  # essentially depends on top var
                seen.add(r.tobytes())
        total += len(seen)
    return total

def check(name, got, want, log):
    ok = got == want
    log.append((name, got, want, ok))
    return ok

def main():
    log, failures = [], 0
    # --- closed-form anchors, both implementations ---
    for m in (3, 5, 8):
        par = W.parity(m)
        for fn, val, nm in ((dtsize_v2, 2**m - 1, f'dtsize_v2(parity{m})'),
                            (W.dtsize, 2**m - 1, f'dtsize_v1(parity{m})')):
            if not check(nm, fn(par), val, log): failures += 1
        if not check(f'robdd_v2(parity{m},nat)', robdd_v2(par, list(range(m))), 2*m - 1, log): failures += 1
        if not check(f'robdd_v1(parity{m},nat)', W.robdd_size(par, list(range(m))), 2*m - 1, log): failures += 1
        andm = (W.bits(m).prod(0)).astype(np.uint8)
        if not check(f'dtsize_v2(AND{m})', dtsize_v2(andm), m, log): failures += 1
        if not check(f'robdd_v2(AND{m},nat)', robdd_v2(andm, list(range(m))), m, log): failures += 1
    # --- exhaustive cross-validation at n=3: all 256 functions, both impls ---
    bad = 0
    for fv in range(256):
        arr = np.array([(fv >> j) & 1 for j in range(8)], dtype=np.uint8)
        if W.dtsize(arr) != dtsize_v2(arr): bad += 1
        for o in ([0,1,2], [2,1,0], [1,0,2]):
            if W.robdd_size(arr, o) != robdd_v2(arr, o): bad += 1
    if not check('n=3 exhaustive v1==v2 (256 fns x sizes/orders)', bad, 0, log): failures += 1
    # --- random cross-validation at n=8 and n=10 ---
    rng = np.random.default_rng(0)
    bad = 0
    for m in (8, 10):
        for _ in range(10):
            arr = rng.integers(0, 2, 2**m).astype(np.uint8)
            if W.dtsize(arr) != dtsize_v2(arr): bad += 1
            o = list(rng.permutation(m))
            if W.robdd_size(arr, o) != robdd_v2(arr, o): bad += 1
    if not check('random n=8,10 v1==v2 (20 fns)', bad, 0, log): failures += 1
    # --- zoo spot checks at n=12 (positional DP is slow; check 3 functions) ---
    for name, f in (('tribes4x3', W.tribes(4, 3)), ('ip12', W.ip(6)), ('parity12', W.parity(12))):
        if not check(f'dtsize zoo {name} v1==v2', W.dtsize(f), dtsize_v2(f), log): failures += 1
        if not check(f'robdd zoo {name} v1==v2 (nat)', W.robdd_size(f, list(range(12))),
                     robdd_v2(f, list(range(12))), log): failures += 1
    # --- verify stored zoo results reproduce ---
    stored = json.load(open(os.path.join(W.RES, 'worldB.json')))['zoo']
    bad = []
    for name, ctor in (('parity12', lambda: W.parity(12)), ('ip12', lambda: W.ip(6)),
                       ('random12_a', lambda: W.randf(12, 1)), ('prf12_a', lambda: W.prf(12, 'k1'))):
        f = ctor()
        if dtsize_v2(f) != stored[name]['dtsize']: bad.append(name)
    if not check('stored zoo dtsize reproduces (4 fns, independent impl)', bad, [], log): failures += 1

    with open(os.path.join(W.RES, 'verify_worldB.txt'), 'w') as fh:
        for nm, got, want, ok in log:
            fh.write(f"{'PASS' if ok else 'FAIL'}  {nm}: got={got} want={want}\n")
        fh.write(f"\n{'ALL CHECKS PASSED' if failures == 0 else f'{failures} FAILURES'}\n")
    print('ALL CHECKS PASSED' if failures == 0 else f'{failures} FAILURES')
    for nm, got, want, ok in log:
        if not ok: print('FAIL', nm, got, want)

if __name__ == '__main__':
    main()
