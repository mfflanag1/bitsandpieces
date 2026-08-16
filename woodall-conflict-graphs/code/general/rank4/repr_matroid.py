"""Representable matroids over GF(q) and the rank-4 pure-matroid lemma test.

We hunt for a counterexample to the RANK-4 ANALOG OF ACZ LEMMA 6.7:
  "Any rank-4 matroid M on 12 elements whose ground set partitions into 3 bases
   can be RE-partitioned into 3 bases Q1,Q2,Q3 so that some pair-union
   M|(Qi u Qj) (rank 4, 8 elements) is strongly base orderable."
Negation (a counterexample): a 3-base-partitionable rank-4 matroid on 12 elements
such that for EVERY partition into 3 bases, ALL THREE pair-unions are non-SBO.

Representable matroids (esp. over GF(2)) are a rich source of M(K4)-minors, which
force non-SBO, so they are the natural hunting ground.
"""
import sys, os, itertools, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))            # woodall/general/rank4
from matroid import Matroid, is_sbo


def gf_rank(cols, q):
    """Rank of a list of column vectors (tuples) over GF(q). Gaussian elimination."""
    if not cols:
        return 0
    rows = len(cols[0])
    mat = [list(c) for c in cols]  # each col is a vector; treat cols as rows for elim
    # we want rank of the matrix whose columns are these vectors => rank of their span
    # do elimination on the set of vectors
    basis = []
    for v in mat:
        v = v[:]
        for b in basis:
            # find pivot of b
            piv = next(i for i in range(rows) if b[i] != 0)
            if v[piv] != 0:
                factor = (v[piv] * pow(b[piv], q - 2, q)) % q if q > 2 else v[piv]
                v = [(v[i] - factor * b[i]) % q for i in range(rows)]
        if any(x != 0 for x in v):
            basis.append(v)
    return len(basis)


def matroid_from_matrix(cols, q, rank=4):
    """Build Matroid on ground {0..n-1} with bases = rank-subsets of columns that
    are independent (span dimension == rank)."""
    n = len(cols)
    bases = []
    for c in itertools.combinations(range(n), rank):
        sub = [cols[i] for i in c]
        if gf_rank(sub, q) == rank:
            bases.append(frozenset(c))
    if not bases:
        return None
    return Matroid(range(n), bases)


def three_partitions(M, limit=None):
    ground = set(M.ground)
    r = M.r
    if len(ground) != 3 * r:
        return
    bases = list(M.bases)
    seen = set()
    cnt = 0
    for B1 in bases:
        rem1 = ground - B1
        for B2 in bases:
            if B2 & B1:
                continue
            B3 = frozenset(rem1 - B2)
            if len(B3) == r and B3 in M.bases:
                key = frozenset([B1, B2, B3])
                if key in seen:
                    continue
                seen.add(key)
                yield (B1, B2, B3)
                cnt += 1
                if limit and cnt >= limit:
                    return


def lemma_holds(M, sbo_cache):
    """Does SOME 3-base-partition have SOME SBO pair-union? Returns (holds, npart)."""
    npart = 0
    for parts in three_partitions(M):
        npart += 1
        for i, j in ((0, 1), (0, 2), (1, 2)):
            sub = frozenset(parts[i] | parts[j])
            if sub not in sbo_cache:
                sbo_cache[sub] = is_sbo(M.restrict(sub))
            if sbo_cache[sub]:
                return True, npart
    return (npart == 0), npart  # if no partition, vacuously... treat as N/A


def random_gf2_matrix(n=12, r=4, rng=None):
    rng = rng or random
    cols = set()
    while len(cols) < n:
        v = tuple(rng.randint(0, 1) for _ in range(r))
        if any(v):  # nonzero (loopless); allow only distinct (simple)
            cols.add(v)
    return list(cols)


def search_gf2(trials=2000, seed0=0, verbose=False):
    """Search GF(2)-representable rank-4 12-element matroids for a lemma counterexample."""
    found = []
    tested = part_ok = 0
    holds_cnt = 0
    for t in range(trials):
        rng = random.Random(seed0 + t)
        cols = random_gf2_matrix(12, 4, rng)
        M = matroid_from_matrix(cols, 2, rank=4)
        if M is None or len(M.bases) == 0:
            continue
        # need 3-base-partitionable
        parts = list(three_partitions(M, limit=1))
        if not parts:
            continue
        tested += 1
        part_ok += 1
        sbo_cache = {}
        holds, npart = lemma_holds(M, sbo_cache)
        if holds:
            holds_cnt += 1
        else:
            print(f"  *** GF(2) COUNTEREXAMPLE seed={seed0+t}: cols={cols} npart={npart}")
            found.append(cols)
        if verbose and tested <= 3:
            print(f"  t={t}: nbases={len(M.bases)} npart={npart} holds={holds}")
    print(f"[GF2 search] tested(3-partitionable)={tested}  lemma_holds={holds_cnt}  "
          f"counterexamples={len(found)}")
    return found


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("trials", type=int, nargs="?", default=1000)
    ap.add_argument("--seed", type=int, default=0)
    args = ap.parse_args()
    search_gf2(args.trials, seed0=args.seed, verbose=True)
