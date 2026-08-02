"""World B: decision-tree / branching-program toy universe (DISCOVERY implementation).

Conventions (documented, fixed):
- A function on m variables is a numpy uint8 array of length 2^m; entry at
  index x is f(x) where bit i of x is variable x_i.
- DTsize(f) = number of internal nodes of an optimal (adaptive, any variable
  order) decision tree. Constant functions have DTsize 0.
- ROBDD_pi(f) = number of internal nodes of the reduced OBDD under variable
  order pi (pi[0] tested first). We report BDD(f) = min over a fixed sample of
  orders (natural, reversed, interleaved, 3 seeded random) -> an UPPER bound
  on best-order ROBDD size; hence glue = DTsize/BDD is a LOWER bound on
  best-order glue for structured functions. This is stated wherever used.
- glue(f) = DTsize(f) / max(BDD(f),1): the reuse-necessity ratio between the
  tree-structured model (no merging of isomorphic subcomputations) and the
  DAG-structured model (merging allowed).
"""
import numpy as np, hashlib, json, sys, os

RES = os.path.join(os.path.dirname(__file__), '..', 'results')

# ---------- index machinery ----------
_IDX = {}
def idx(m, i, b):
    """Indices of length-2^m array where variable i == b."""
    key = (m, i, b)
    if key not in _IDX:
        a = np.arange(2**m)
        _IDX[key] = np.nonzero(((a >> i) & 1) == b)[0]
    return _IDX[key]

def split(arr, i):
    m = arr.size.bit_length() - 1
    return arr[idx(m, i, 0)], arr[idx(m, i, 1)]

# ---------- DT size / depth (memoized on content) ----------
_DTS = {}
def dtsize(arr):
    k = arr.tobytes()
    v = _DTS.get(k)
    if v is not None: return v
    if arr.min() == arr.max():
        _DTS[k] = 0; return 0
    m = arr.size.bit_length() - 1
    best = None
    for i in range(m):
        a0, a1 = split(arr, i)
        s = dtsize(a0) + dtsize(a1) + 1
        if best is None or s < best: best = s
    _DTS[k] = best
    return best

_DTD = {}
def dtdepth(arr):
    k = arr.tobytes()
    v = _DTD.get(k)
    if v is not None: return v
    if arr.min() == arr.max():
        _DTD[k] = 0; return 0
    m = arr.size.bit_length() - 1
    best = min(max(dtdepth(split(arr, i)[0]), dtdepth(split(arr, i)[1])) + 1
               for i in range(m))
    _DTD[k] = best
    return best

# ---------- ROBDD size for a given order ----------
def robdd_size(arr, order):
    """order: list of variables, order[0] tested first. Returns internal node count.
    Method: permute variables so order becomes (MSB..LSB), then hash-consed
    recursive construction splitting on MSB."""
    m = arr.size.bit_length() - 1
    assert sorted(order) == list(range(m))
    # permute: new index bit (m-1-j) holds old variable order[j]
    a = np.arange(2**m)
    newpos = np.zeros(2**m, dtype=np.int64)
    for j, v in enumerate(order):
        newpos |= (((a >> v) & 1) << (m - 1 - j))
    p = np.empty(2**m, dtype=arr.dtype)
    p[newpos] = arr
    memo, count = {}, [0]
    def node(sub):
        k = sub.tobytes()
        if k in memo: return memo[k]
        if sub.min() == sub.max():
            memo[k] = ('T', int(sub[0])); return memo[k]
        h = sub.size // 2
        lo, hi = node(sub[:h]), node(sub[h:])
        if lo == hi:
            memo[k] = lo; return lo
        count[0] += 1
        memo[k] = ('N', count[0])
        return memo[k]
    node(p)
    return count[0]

def bdd_size(arr, extra_orders=()):
    m = arr.size.bit_length() - 1
    orders = [list(range(m)), list(range(m))[::-1]]
    il = [v for pair in zip(range(m // 2), range(m // 2, m)) for v in pair]
    il += [v for v in range(m) if v not in il]
    orders.append(il)
    rng = np.random.default_rng(7)
    for _ in range(3):
        orders.append(list(rng.permutation(m)))
    orders.extend(extra_orders)
    return min(robdd_size(arr, o) for o in orders)

def anf_degree(arr):
    """F2 (algebraic normal form) degree via Mobius transform."""
    m = arr.size.bit_length() - 1
    c = arr.copy().astype(np.uint8)
    for i in range(m):
        z, o = idx(m, i, 0), idx(m, i, 1)
        c[o] ^= c[z]
    on = np.nonzero(c)[0]
    if on.size == 0: return 0
    return max(bin(int(x)).count('1') for x in on)

def measures(arr):
    d = dtsize(arr); b = bdd_size(arr)
    return dict(n=arr.size.bit_length() - 1, density=float(arr.mean()),
                dtsize=int(d), dtdepth=int(dtdepth(arr)), bdd=int(b),
                glue=round(d / max(b, 1), 2), anf_deg=int(anf_degree(arr)))

# ---------- function zoo ----------
def bits(m):
    a = np.arange(2**m)
    return np.stack([((a >> i) & 1) for i in range(m)]).astype(np.uint8)

def parity(m): return (bits(m).sum(0) % 2).astype(np.uint8)
def majority(m): return (bits(m).sum(0) * 2 > m).astype(np.uint8)
def mod3(m): return (bits(m).sum(0) % 3 == 0).astype(np.uint8)
def tribes(w, t):  # OR of t ANDs of w, m = w*t
    B = bits(w * t)
    return (np.stack([B[j*w:(j+1)*w].prod(0) for j in range(t)]).max(0)).astype(np.uint8)
def ip(h):  # inner product mod 2 on 2h vars
    B = bits(2 * h)
    return ((B[:h] * B[h:]).sum(0) % 2).astype(np.uint8)
def mult_mid(h):  # middle bit of h-bit * h-bit product
    a = np.arange(2**(2*h)); x, y = a & (2**h - 1), a >> h
    return (((x * y) >> (h - 1)) & 1).astype(np.uint8)
def mux(abits):  # abits address bits + 2^abits data bits
    m = abits + 2**abits
    B = bits(m)
    addr = sum(B[i].astype(np.int64) << i for i in range(abits))
    out = np.zeros(2**m, dtype=np.uint8)
    for d in range(2**abits):
        out[addr == d] = B[abits + d][addr == d]
    return out
def clique3_k5():  # 10 edge variables of K5; 1 iff a triangle exists
    edges = [(i, j) for i in range(5) for j in range(i+1, 5)]
    eidx = {e: k for k, e in enumerate(edges)}
    B = bits(10)
    out = np.zeros(2**10, dtype=np.uint8)
    for a in range(5):
        for b in range(a+1, 5):
            for c in range(b+1, 5):
                out |= B[eidx[(a,b)]] & B[eidx[(a,c)]] & B[eidx[(b,c)]]
    return out
def randf(m, seed):
    return np.random.default_rng(seed).integers(0, 2, 2**m).astype(np.uint8)
def prf(m, key):
    out = np.empty(2**m, dtype=np.uint8)
    for x in range(2**m):
        out[x] = hashlib.sha256(f"{key}|{x}".encode()).digest()[0] & 1
    return out

def restrict(arr, fixed):  # fixed: dict var->bit; renames remaining vars in order
    m = arr.size.bit_length() - 1
    cur = arr
    for v in sorted(fixed, reverse=True):
        cur = split(cur, v)[fixed[v]]  # splitting highest first keeps lower vars' indices
    return cur

def random_restriction(m, p, rng):
    return {i: int(rng.integers(0, 2)) for i in range(m) if rng.random() > p}

# ---------- experiments ----------
def e1_zoo():
    zoo = {
        'parity12': parity(12), 'majority12': majority(12), 'mod3_12': mod3(12),
        'tribes4x3': tribes(4, 3), 'ip12': ip(6), 'mult12': mult_mid(6),
        'mux11': mux(3), 'clique3_k5': clique3_k5(),
        'random12_a': randf(12, 1), 'random12_b': randf(12, 2),
        'prf12_a': prf(12, 'k1'), 'prf12_b': prf(12, 'k2'),
    }
    return {name: measures(f) for name, f in zoo.items()}

def e2_random_vs_prf(m=12, k=8):
    rows = {'random': [], 'prf': []}
    for s in range(k):
        rows['random'].append(measures(randf(m, 100 + s)))
        rows['prf'].append(measures(prf(m, f'key{s}')))
    def agg(rs):
        return {q: dict(mean=float(np.mean([r[q] for r in rs])),
                        std=float(np.std([r[q] for r in rs])))
                for q in ('dtsize', 'dtdepth', 'bdd', 'glue', 'anf_deg')}
    return {k2: agg(v) for k2, v in rows.items()}

def e3_restrictions():
    fams = {'parity12': parity(12), 'tribes4x3': tribes(4, 3), 'ip12': ip(6),
            'mult12': mult_mid(6), 'random12': randf(12, 1), 'prf12': prf(12, 'k1')}
    rng = np.random.default_rng(42)
    out = {}
    for name, f in fams.items():
        m = f.size.bit_length() - 1
        out[name] = {}
        for p in (0.75, 0.5):
            gs, dd = [], []
            for _ in range(30):
                r = restrict(f, random_restriction(m, p, rng))
                if r.size <= 1 or r.min() == r.max():
                    gs.append(0.0); dd.append(0); continue
                gs.append(dtsize(r) / max(bdd_size(r), 1))
                dd.append(dtdepth(r))
            out[name][str(p)] = dict(glue_mean=round(float(np.mean(gs)), 2),
                                     glue_max=round(float(np.max(gs)), 2),
                                     dtdepth_mean=round(float(np.mean(dd)), 2))
    return out

def e4_counterexample():
    """Falsify 'glue is monotone non-increasing under restriction'.
    Construction: f(z, x) = z ? parity8(x) : R(x) with R random."""
    R = randf(8, 5)
    par8 = parity(8)
    f = np.concatenate([R, par8])  # variable z is the MSB (index 8)
    gf = dtsize(f) / max(bdd_size(f), 1)
    g1 = dtsize(par8) / max(bdd_size(par8), 1)
    g0 = dtsize(R) / max(bdd_size(R), 1)
    # small exhaustive check at n=3: max increase glue(f|x_i=b)-glue(f) over ALL f
    best = None
    for fv in range(256):
        arr = np.array([(fv >> j) & 1 for j in range(8)], dtype=np.uint8)
        if arr.min() == arr.max(): continue
        g = dtsize(arr) / max(bdd_size(arr), 1)
        for i in range(3):
            for b in (0, 1):
                r = restrict(arr, {i: b})
                if r.min() == r.max(): continue
                gr = dtsize(r) / max(bdd_size(r), 1)
                if best is None or gr - g > best[0]:
                    best = (gr - g, fv, i, b, g, gr)
    return dict(hybrid=dict(glue_f=round(gf, 2), glue_z1_parity=round(g1, 2),
                            glue_z0_random=round(g0, 2),
                            increase=bool(g1 > gf)),
                n3_exhaustive_max_increase=dict(delta=round(best[0], 3), f=best[1],
                                                var=best[2], bit=best[3],
                                                glue_before=round(best[4], 3),
                                                glue_after=round(best[5], 3)))

if __name__ == '__main__':
    out = {}
    print('E1 zoo...'); out['zoo'] = e1_zoo()
    print('E2 random vs prf...'); out['random_vs_prf'] = e2_random_vs_prf()
    print('E3 restrictions...'); out['restrictions'] = e3_restrictions()
    print('E4 counterexample...'); out['counterexample'] = e4_counterexample()
    os.makedirs(RES, exist_ok=True)
    with open(os.path.join(RES, 'worldB.json'), 'w') as fh:
        json.dump(out, fh, indent=1)
    for name, m in out['zoo'].items():
        print(f"{name:12s} n={m['n']:2d} dts={m['dtsize']:5d} dtd={m['dtdepth']:2d} "
              f"bdd={m['bdd']:4d} glue={m['glue']:8.2f} deg={m['anf_deg']:2d}")
    print(json.dumps(out['random_vs_prf'], indent=1))
    print(json.dumps(out['counterexample'], indent=1))
