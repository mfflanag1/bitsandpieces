"""Replay labelled witnesses from scratch and prove finite-master exhaustion."""
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
from math import comb, gcd
from pathlib import Path
import subprocess

CADICAL = Path("cadical")
DRAT = Path("drat-trim")


def ratios(n, m):
    bounds = sorted(Fraction(p, q) for p in range(1, m) for q in range(1, m)
                    if p > 2*q and p+(n-1)*q <= m-1 and gcd(p,q) == 1)
    ends = [Fraction(2)] + bounds
    return [(a+b)/2 for a,b in zip(ends, ends[1:])] + [ends[-1]+1]


@lru_cache(None)
def rat(a, b):
    return Fraction(a, b)


def interval(n, first, k, owners):
    """Intersect every owned-chore removal with every rival using A+B*r<=0."""
    if len(owners) != sum(k) or any(a < 0 or a >= n for a in owners):
        raise ValueError("Incomplete allocation or invalid owner")
    types = [t for t, count in enumerate(k) for _ in range(count)]
    lower, upper = Fraction(2), None
    items = [[] for _ in range(n)]
    for t, owner in zip(types,owners):
        items[owner].append(t)
    # Fully independent type definition as explicit row tables.
    for range_of_owners, cheap_types in ((range(first), (1,3)), (range(first,n), (2,3))):
        low = [sum(t in cheap_types for t in bundle) for bundle in items]
        high = [len(bundle)-lc for bundle,lc in zip(items,low)]
        for i in range_of_owners:
            for t in items[i]:
                s_low, s_high = low[i]-(t in cheap_types), high[i]-(t not in cheap_types)
                for j in range(n):
                    if i == j:
                        continue
                    a,b = s_low-low[j], s_high-high[j]
                    if b == 0:
                        if a > 0:
                            return None
                    elif b < 0:
                        val = rat(-a, b)
                        if val > lower:
                            lower = val
                    else:
                        val = rat(-a, b)
                        if upper is None or val < upper:
                            upper = val
                if upper is not None and upper < lower:
                    return None
    return lower, upper


def continuous_cover(intervals):
    right = Fraction(2)
    for lo, hi in sorted(intervals, key=lambda ab: ab[0]):
        if lo > right:
            return False
        if hi is None:
            return True
        right = max(right, hi)
    return False


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(n, first, m, folder):
    folder = Path(folder)
    grid = ratios(n, m)
    k_set = [(a,b,c,m-a-b-c) for a in range(m+1) for b in range(m+1-a)
             for c in range(m+1-a-b)]
    if len(k_set) != comb(m+3,3):
        raise RuntimeError("Composition census failed")
    received = {k: [] for k in k_set}
    pool = folder/"witnesses.tsv"
    rows = 0
    for line in pool.read_text().splitlines():
        a,b,c,d,w = line.split()
        k = tuple(map(int,(a,b,c,d)))
        if k not in received:
            raise ValueError(f"Bad column counts: {k}")
        exact = interval(n, first, k, [int(c) for c in w])
        if exact is None or not any(exact[0] <= r and (exact[1] is None or r <= exact[1]) for r in grid):
            raise ValueError(f"Invalid witness in pool: {line}")
        received[k].append(exact)
        rows += 1

    # Atom (k, i) means this composition and ratio chamber is a counterexample.
    # The positive clause chooses one. Each verified covering witness entails
    # a negative unit for each (k, i) in its validity interval.
    total = len(grid)*len(k_set)
    exclusions = []
    continuously = 0
    for ki, k in enumerate(k_set):
        if continuous_cover(received[k]):
            continuously += 1
        for ri,r in enumerate(grid):
            if any(lo <= r and (hi is None or r <= hi) for lo,hi in received[k]):
                exclusions.append(1+ki*len(grid)+ri)
    cnf = folder/"master.cnf"
    # Bound clause width so external proof checkers never need a very long
    # positive selector clause. Setting the root forces a leaf selection.
    tree = []
    leaves = list(range(1, total+1))
    variables = total
    while len(leaves) > 32:
        parents = []
        for position in range(0, len(leaves), 32):
            variables += 1
            parents.append(variables)
            tree.append([-variables, *leaves[position:position+32]])
        leaves = parents
    tree.append(leaves)
    with cnf.open("w") as f:
        print("p cnf",variables,len(tree)+len(exclusions),file=f)
        for clause in tree:
            print(*clause,0,file=f)
        for atom in exclusions:
            print(-atom,0,file=f)
    proof = folder/"master.drat"
    sat = subprocess.run([str(CADICAL), "--binary=false", str(cnf), str(proof)],
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (folder/"cadical.log").write_text(sat.stdout)
    if sat.returncode != 20 or len(exclusions) != total:
        raise RuntimeError(f"Master incomplete; {total-len(exclusions)} selectors remain")
    drat = subprocess.run([str(DRAT),str(cnf),str(proof)],stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT,text=True)
    (folder/"drat-trim.log").write_text(drat.stdout)
    if drat.returncode != 0 or "s VERIFIED" not in drat.stdout.splitlines():
        raise RuntimeError(f"Master proof failed drat-trim: return {drat.returncode}, output {drat.stdout[-250:]}")
    if continuously != len(k_set):
        raise RuntimeError(f"Coverage gap in the real ratios for {len(k_set)-continuously} compositions")
    result = dict(n=n, group_sizes=[first,n-first], m=m, grid=list(map(str,grid)),
                  compositions=len(k_set), covered_finite_selectors=len(exclusions),
                  compositions_covered_continuously_for_all_r_ge_2=continuously,
                  witness_rows=rows, master="UNSAT", drat_trim="s VERIFIED",
                  hashes={p.name:digest(p) for p in (pool,cnf,proof,folder/"drat-trim.log")})
    (folder/"checked.json").write_text(json.dumps(result,indent=2)+"\n")
    return result
