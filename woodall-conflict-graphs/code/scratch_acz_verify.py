"""
TASK 1 verification: does size-3-purity force rho(3,D)=0 (hence 3 dijoins via ACZ)?

Chain to verify empirically over ALL size-3-pure DAGs n<=7:
  (A) every dicut delta^+(X) is a disjoint union of inclusion-minimal dicuts
  (B) hence every dicut size == 0 mod 3
  (C) hence every vertex imbalance beta_v = outdeg-indeg == 0 mod 3
  (D) hence rho(3,D)=0  (m_v = 0 for all v)
Also: does the SAT packer actually find 3 disjoint dijoins in every such DAG?
"""
from itertools import combinations
from verifier import Digraph, min_dicut, all_dicuts, sources, dicut_arcs, pack_exists
from tau3_theory import minimal_dicuts, cut_size_profile


def betas(D):
    b = [0] * D.n
    for (u, v) in D.arcs:
        b[u] += 1
        b[v] -= 1
    return b


def is_disjoint_union_of_minimals(cut, minimals):
    """Can `cut` (frozenset of arc idx) be partitioned into disjoint minimal dicuts?
    Greedy/backtrack over minimals that are subsets of cut."""
    cand = [M for M in minimals if M <= cut]
    target = set(cut)

    def bt(remaining, avail):
        if not remaining:
            return True
        # pick an arbitrary arc still to cover
        a = next(iter(remaining))
        for M in avail:
            if a in M and M <= remaining:
                if bt(remaining - M, avail):
                    return True
        return False

    return bt(target, cand)


def check_dag(D):
    dc = all_dicuts(D)
    tau, _ = min_dicut(D)
    if tau == float('inf') or tau != 3:
        return None
    prof, mins = cut_size_profile(D, dc)
    all_size3 = set(prof.keys()) == {3}
    if not all_size3:
        return None  # only interested in size-3-pure
    # (B) all dicut sizes == 0 mod 3
    sizes_ok = all(len(C) % 3 == 0 for C in dc)
    # (A) every dicut is disjoint union of minimal dicuts
    minimals = [M for M in mins]  # all minimal dicuts (all size 3 here)
    decomp_ok = all(is_disjoint_union_of_minimals(C, minimals) for C in dc)
    # (C) betas == 0 mod 3
    b = betas(D)
    betas_ok = all(x % 3 == 0 for x in b)
    # (D) rho: m_v = beta_v mod 3 (representative 0..2); rho = sum(m_v)/3
    m = [x % 3 for x in b]
    rho = sum(m) / 3.0
    # actual packing
    pack3 = pack_exists(D, 3, dc)
    return dict(sizes_ok=sizes_ok, decomp_ok=decomp_ok, betas_ok=betas_ok,
                rho=rho, pack3=pack3, n=D.n, arcs=list(D.arcs),
                maxcut=max(len(C) for C in dc))


def sweep(nmax=7):
    total = 0
    fail_sizes = fail_decomp = fail_betas = rho_nonzero = packfail = 0
    maxcut_seen = 0
    examples_bad = []
    for n in range(2, nmax + 1):
        slots = [(i, j) for i in range(n) for j in range(i + 1, n)]
        S = len(slots)
        for mask in range(1 << S):
            arcs = [slots[k] for k in range(S) if (mask >> k) & 1]
            if len(arcs) < 3:
                continue
            D = Digraph(n, arcs)
            r = check_dag(D)
            if r is None:
                continue
            total += 1
            maxcut_seen = max(maxcut_seen, r['maxcut'])
            if not r['sizes_ok']:
                fail_sizes += 1
                if len(examples_bad) < 5: examples_bad.append(('sizes', r))
            if not r['decomp_ok']:
                fail_decomp += 1
                if len(examples_bad) < 5: examples_bad.append(('decomp', r))
            if not r['betas_ok']:
                fail_betas += 1
                if len(examples_bad) < 5: examples_bad.append(('betas', r))
            if r['rho'] != 0.0:
                rho_nonzero += 1
            if not r['pack3']:
                packfail += 1
                examples_bad.append(('packfail', r))
        print(f"  n={n} done, cumulative size-3-pure tau=3 DAGs: {total}")
    print("=" * 60)
    print(f"total size-3-pure tau=3 DAGs (n<=7): {total}")
    print(f"max dicut size seen: {maxcut_seen}")
    print(f"dicut-size !=0 mod3 : {fail_sizes}")
    print(f"NOT disjoint-union of minimals: {fail_decomp}")
    print(f"beta_v !=0 mod3 (some v): {fail_betas}")
    print(f"rho != 0: {rho_nonzero}")
    print(f"pack3 FAIL (no 3 dijoins): {packfail}")
    for tag, r in examples_bad[:10]:
        print(f"  [{tag}] n={r['n']} arcs={r['arcs']} rho={r['rho']} pack3={r['pack3']}")


if __name__ == "__main__":
    import sys
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    sweep(nmax)
