"""Fast crux check: in every size-3-pure tau=3 DAG (n<=7), are all beta_v==0 mod3,
all dicut sizes ==0 mod3, and is every dicut a disjoint union of minimal dicuts?"""
from verifier import Digraph, sources, dicut_arcs
from tau3_theory import minimal_dicuts


def analyze_fast(D):
    # enumerate dicuts (arc-index frozensets) with sizes; get tau
    dcuts = []
    seen = set()
    tau = None
    for S in sources(D):
        cut = frozenset(dicut_arcs(D, S))
        if not cut:
            return None  # tau=0, disconnected
        if cut not in seen:
            seen.add(cut)
            dcuts.append(cut)
        w = len(cut)
        if tau is None or w < tau:
            tau = w
    if tau != 3:
        return None
    mins = minimal_dicuts(D, dcuts)
    if any(len(M) != 3 for M in mins):
        return None  # not size-3-pure
    return dcuts, mins


def decomp_ok(cut, mins3):
    """cut a disjoint union of size-3 minimal dicuts?"""
    cand = [M for M in mins3 if M <= cut]

    def bt(rem):
        if not rem:
            return True
        a = min(rem)
        for M in cand:
            if a in M and M <= rem:
                if bt(rem - M):
                    return True
        return False
    return bt(set(cut))


def run(nmax=7):
    tot = fb = fs = fd = 0
    ex = []
    for n in range(2, nmax + 1):
        slots = [(i, j) for i in range(n) for j in range(i + 1, n)]
        Snum = len(slots)
        cnt = 0
        for mask in range(1 << Snum):
            arcs = [slots[k] for k in range(Snum) if (mask >> k) & 1]
            if len(arcs) < 3:
                continue
            D = Digraph(n, arcs)
            r = analyze_fast(D)
            if r is None:
                continue
            dcuts, mins = r
            tot += 1
            cnt += 1
            b = [0] * n
            for (u, v) in arcs:
                b[u] += 1
                b[v] -= 1
            if any(x % 3 for x in b):
                fb += 1
                if len(ex) < 4: ex.append(('beta', arcs, b))
            if any(len(C) % 3 for C in dcuts):
                fs += 1
                if len(ex) < 4: ex.append(('size', arcs, [len(C) for C in dcuts]))
            if not all(decomp_ok(C, mins) for C in dcuts):
                fd += 1
                if len(ex) < 4: ex.append(('decomp', arcs, None))
        print(f"  n={n}: {cnt} size-3-pure tau=3 DAGs")
    print("=" * 55)
    print(f"total size-3-pure tau=3 DAGs n<={nmax}: {tot}")
    print(f"  beta_v != 0 mod3 (some v): {fb}")
    print(f"  dicut size != 0 mod3     : {fs}")
    print(f"  dicut NOT disj-union mins : {fd}")
    for tag, arcs, extra in ex:
        print(f"   [{tag}] arcs={arcs} {extra}")


if __name__ == "__main__":
    import sys
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
