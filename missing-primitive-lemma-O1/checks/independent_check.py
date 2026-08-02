"""Independent re-implementation of every computed fact that the proof of
Lemma O1 for n <= 6 consumes. Pure Python (standard library only); shares no
code with the original repository's scripts.

Conventions. A Boolean function on m variables is an integer truth table t:
bit x of t is f(x), where x = sum_i x_i 2^i. DTsize = number of internal nodes
of a smallest decision tree. An OBDD's size counts non-terminal nodes only.
natsize = reduced-OBDD size in the order x_{m-1}, ..., x_0 (top to bottom).
BDD* = minimum OBDD size over all m! orders. glue = DTsize / BDD* (glue of a
constant is taken to be 0).

Checks:
  A. n = 1..4, exhaustive: max glue and the full list of maximizers.
  B. n = 4 base facts F1-F3 (+ max DTsize of non-affine functions at BDD* = 7)
     and F4 (edge-isoperimetry, exhaustive over all 2^16 subsets).
  C. m = 5 two-defect table: DTsize and BDD* (all 120 orders) of
     parity_5 XOR 1_{0, b} for every b != 0.
  D. m = 5 caps: cap5(c) = max DTsize over 5-variable functions with
     natsize <= c, for c = 5..8, computed exactly (no claimed value is used
     to prune).
"""
import itertools
import sys
from functools import lru_cache


def cofactor(t, m, i, b):
    """Truth table (m-1 vars) of f with x_i fixed to b; remaining variables keep
    their relative order."""
    out = 0
    for y in range(1 << (m - 1)):
        lo = y & ((1 << i) - 1)
        hi = y >> i
        x = lo | (b << i) | (hi << (i + 1))
        if (t >> x) & 1:
            out |= 1 << y
    return out


@lru_cache(maxsize=None)
def dtsize(t, m):
    full = (1 << (1 << m)) - 1
    if t == 0 or t == full:
        return 0
    best = None
    for i in range(m):
        c0, c1 = cofactor(t, m, i, 0), cofactor(t, m, i, 1)
        if c0 == c1:
            continue
        v = 1 + dtsize(c0, m - 1) + dtsize(c1, m - 1)
        if best is None or v < best:
            best = v
    return best


def obdd_nodes(t, m, order):
    """Set of nodes (level, subfunction) of the reduced OBDD of t for the given
    order (list of variable indices, top first). Subfunctions are truth tables
    over the variables order[level:], re-indexed so that order[-1] is bit 0."""
    # re-index t so that variable order[k] becomes bit (m-1-k)
    perm = 0
    for x in range(1 << m):
        if (t >> x) & 1:
            y = 0
            for k, v in enumerate(order):
                if (x >> v) & 1:
                    y |= 1 << (m - 1 - k)
            perm |= 1 << y
    nodes = set()
    level = {perm}
    for k in range(m):
        r = m - k                      # number of remaining variables
        half = 1 << (r - 1)
        mask = (1 << half) - 1
        nxt = set()
        for g in level:
            lo, hi = g & mask, g >> half   # top remaining variable = bit r-1
            if lo == hi:
                nxt.add(lo)
            else:
                nodes.add((k, g))
                nxt.add(lo)
                nxt.add(hi)
        level = nxt
    return nodes


def bddstar(t, m):
    return min(len(obdd_nodes(t, m, list(o)))
               for o in itertools.permutations(range(m)))


def parity(m, c=0):
    t = 0
    for x in range(1 << m):
        if (bin(x).count('1') + c) % 2:
            t |= 1 << x
    return t


def main():
    ok = True

    def report(name, cond, extra=''):
        nonlocal ok
        ok &= bool(cond)
        print(('PASS ' if cond else 'FAIL ') + name + (f'  [{extra}]' if extra else ''))
        sys.stdout.flush()

    # ---------------- A. exhaustive n <= 4 ----------------
    tables4 = {}
    for m in range(1, 5):
        best, arg = -1.0, []
        for t in range(1 << (1 << m)):
            d = dtsize(t, m)
            b = bddstar(t, m)
            if m == 4:
                tables4[t] = (d, b)
            g = 0.0 if b == 0 else d / b
            if g > best + 1e-12:
                best, arg = g, [t]
            elif abs(g - best) <= 1e-12:
                arg.append(t)
        par = {parity(m, 0), parity(m, 1)}
        target = (2 ** m - 1) / (2 * m - 1)
        uniq = set(arg) == par
        print(f'n={m}: max glue = {best:.6f} (parity value {target:.6f}); '
              f'{len(arg)} maximizer(s): {[hex(a) for a in arg][:8]}')
        if m >= 3:
            report(f'O1 at n={m}: max glue = (2^n-1)/(2n-1), attained only by +-parity',
                   abs(best - target) < 1e-12 and uniq)
        else:
            print(f'      note: at n={m} parity is a maximizer but '
                  f'{"is" if uniq else "is NOT"} the unique one')

    # ---------------- B. n = 4 base facts ----------------
    maxdt = {}
    for t, (d, b) in tables4.items():
        if t in (0, 0xFFFF):
            continue
        maxdt[b] = max(maxdt.get(b, 0), d)
    aff = {parity(4, 0), parity(4, 1)}
    report('F1: BDD*<=4 => DTsize<=6; BDD*=5 => <=7; BDD*=6 => <=11',
           max(maxdt.get(k, 0) for k in range(1, 5)) <= 6 and maxdt.get(5, 0) <= 7
           and maxdt.get(6, 0) <= 11, f'max DTsize by BDD*: {dict(sorted(maxdt.items()))}')
    report('F2: DTsize=15 only for +-parity_4',
           {t for t, (d, b) in tables4.items() if d == 15} == aff)
    report('F3: DTsize=14 => BDD*=8',
           all(b == 8 for t, (d, b) in tables4.items() if d == 14))
    nb7 = max(d for t, (d, b) in tables4.items() if b == 7 and t not in aff)
    report('bonus: max DTsize of non-affine functions with BDD*=7 is 13', nb7 == 13, str(nb7))
    worst = min(sum(1 for x in range(16) if (S >> x) & 1 for i in range(4)
                    if not (S >> (x ^ (1 << i))) & 1)
                for S in range(1, 65536) if 2 <= bin(S).count('1') <= 14)
    report('F4: every S in {0,1}^4 with 2<=|S|<=14 has edge cut >= 6', worst >= 6, str(worst))

    # ---------------- C. m = 5 two-defect table ----------------
    p5 = parity(5)
    rows = {}
    for b in range(1, 32):
        t = p5 ^ 1 ^ (1 << b)            # flip f at 0 and at b
        rows.setdefault(bin(b).count('1'), set()).add((dtsize(t, 5), bddstar(t, 5)))
    table = {d: sorted(v) for d, v in sorted(rows.items())}
    print('two-defect parity_5 (distance -> {(DTsize, BDD*)}):', table)
    report('two-defect table at m=5 = (29,10),(28,10),(29,12),(29,12),(29,12) for d=1..5',
           table == {1: [(29, 10)], 2: [(28, 10)], 3: [(29, 12)], 4: [(29, 12)], 5: [(29, 12)]})
    one = p5 ^ 1
    report('one-defect parity_5: DTsize 30, BDD* 11 (Prop. B: 2^5-2, 3*5-4)',
           (dtsize(one, 5), bddstar(one, 5)) == (30, 11))
    report('parity_5 has OBDD size 9 in every order',
           all(len(obdd_nodes(p5, 5, list(o))) == 9 for o in itertools.permutations(range(5))))

    # ---------------- D. m = 5 caps ----------------
    nat = list(range(3, -1, -1))       # natural order x3..x0 for 4-var cofactors
    ns = {t: frozenset(obdd_nodes(t, 4, nat)) for t in range(65536)}
    dts = {t: tables4[t][0] for t in range(65536)}
    caps = {}
    for c in (5, 6, 7, 8):
        pool = sorted((t for t in range(65536) if len(ns[t]) <= c - 1), key=lambda t: -dts[t])
        best = max(dts[t] for t in range(65536) if len(ns[t]) <= c)   # inessential top
        checked = 0
        for i, g0 in enumerate(pool):
            if 1 + 2 * dts[g0] <= best:
                break
            for g1 in pool[i + 1:]:
                if 1 + dts[g0] + dts[g1] <= best:
                    break
                # tops: 5-var node set = {(0, g)} plus cofactor nodes at levels +1
                if len(ns[g0] | ns[g1]) <= c - 1:
                    checked += 1
                    for a, b in ((g0, g1), (g1, g0)):
                        v = dtsize(a | (b << 16), 5)
                        if v > best:
                            best = v
        caps[c] = best
        print(f'cap5({c}) = {best}   ({checked} pairs above the running bound examined)')
    report('cap5(5..8) = 8, 13, 15, 23', caps == {5: 8, 6: 13, 7: 15, 8: 23}, str(caps))
    report('Theorem E crude cases: 1+2*cap5(c) below the thresholds 35,41,46,52 at B*=6..9',
           all(1 + 2 * caps[b - 1] < th for b, th in ((6, 35), (7, 41), (8, 46), (9, 52))))
    print('ALL CHECKS PASSED' if ok else 'SOME CHECKS FAILED')
    return 0 if ok else 1


if __name__ == '__main__':
    raise SystemExit(main())
