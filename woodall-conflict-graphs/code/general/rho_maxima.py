"""Exhaustive certificate: max rho(3,D) over all simple tau=3 DAGs on n vertices,
for n=4..7 (labelled, i.e. one representative per upper-triangular arc mask, matching
the census enumeration).  rho(3,D) = (1/3) sum_v (beta_v mod 3), beta_v=outdeg-indeg.
"""
import sys, itertools
try:
    popcount = int.bit_count            # py3.10+
except AttributeError:
    popcount = lambda x: bin(x).count('1')


def rho_max_for_n(n):
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]   # forward arcs (topo order)
    E = len(edges)
    full = (1 << n) - 1
    best_rho = -1
    best_witness = None
    tau3_count = 0
    for mask in range(1 << E):
        # build inmask[j] and out/in degrees
        inmask = [0] * n
        outdeg = [0] * n
        indeg = [0] * n
        for b, (i, j) in enumerate(edges):
            if mask >> b & 1:
                inmask[j] |= (1 << i)
                outdeg[i] += 1
                indeg[j] += 1
        # tau = TRUE min cut over nonempty proper down-sets S (uncapped; 0 if disconnected)
        tau = None
        for S in range(1, full):                      # nonempty proper
            # down-set test: every j in S has inmask[j] subset of S
            ok = True
            t = S
            while t:
                j = (t & -t).bit_length() - 1
                if inmask[j] & ~S:
                    ok = False
                    break
                t &= t - 1
            if not ok:
                continue
            # cut = arcs from S to complement = sum over j not in S of popcount(inmask[j] & S)
            cut = 0
            t = full & ~S
            while t:
                j = (t & -t).bit_length() - 1
                cut += popcount(inmask[j] & S)
                t &= t - 1
            if tau is None or cut < tau:
                tau = cut
                if tau == 0:
                    break                              # disconnected; cannot be tau=3
        if tau != 3:
            continue                                   # keep only exact tau=3
        tau3_count += 1
        s = sum((outdeg[v] - indeg[v]) % 3 for v in range(n))
        rho = s // 3
        if rho > best_rho:
            best_rho = rho
            best_witness = mask
    return best_rho, tau3_count, best_witness


if __name__ == "__main__":
    ns = [int(x) for x in sys.argv[1:]] or [4, 5, 6]
    for n in ns:
        r, cnt, w = rho_max_for_n(n)
        print(f"n={n}: max_rho={r}  (over {cnt} tau=3 labelled DAGs)  witness_mask={w}",
              flush=True)
