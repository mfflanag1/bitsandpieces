"""Caching policies vs the top-B bound U(B) (Proposition G(i)).

Simulates explicit caching policies with exact model semantics:
- node = (depth n, state y); outcome drawn i.i.d. when the node is first run;
- B nodes per period, all run simultaneously (outcomes visible only next period);
- frontier = first depth whose on-path node has not been run (computed from the
  true path and the cache, independently of the policy's bookkeeping).

Part 1: finite class, state = last outcome (m = 2, p = 1/2), B = 2. U(2) = 1.5.
Part 2: k = 1 count class (state = number of successes), p = 1/2, U(B) from
gate1 output. Policy: "coalescing regions" (see paper, Remark on caching).
"""
import math, random, sys

def run_finite_two_state(T, gap, seed):
    rng = random.Random(seed)
    cache = {}
    def outcome(node):
        if node not in cache:
            cache[node] = rng.random() < 0.5
        return cache[node]
    # true path: Y_0 = 0; Y_{n+1} = outcome at (n, Y_n)
    D, Y = 0, 0
    def advance_frontier():
        nonlocal D, Y
        while (D, Y) in cache:
            Y = int(cache[(D, Y)]); D += 1
    region = None   # candidate set of uncached nodes ahead (all at one depth)
    for t in range(T):
        advance_frontier()
        if region is not None and min(n for n, _ in region) <= D:
            region = None
        if region is None:
            region = [(D + gap, 0), (D + gap, 1)]
        torun = [(D, Y)]
        torun.append(region[0])            # one slot for the region per period
        for nd in torun:
            outcome(nd)
        # update region: drop run node; when a layer is complete, map forward
        region = [nd for nd in region if nd not in cache]
        if not region:
            n = torun[1][0]
            nxt = sorted({(n + 1, int(cache[(n, s)])) for s in (0, 1)
                          if (n, s) in cache})
            # candidates = image of the full layer at depth n
            region = nxt
        # if singleton: chain extension (one node per period)
    advance_frontier()
    return D / T

def run_count(B, T, g, c, seed, p=0.5):
    rng = random.Random(seed)
    cache = {}
    D, X = 0, 0
    def advance_frontier():
        nonlocal D, X
        while (D, X) in cache:
            X += cache[(D, X)]; D += 1
    def walk(nd):
        n, s = nd
        while (n, s) in cache:
            s += cache[(n, s)]; n += 1
        return (n, s)
    regions = []   # list of [anchor_depth, set of uncached candidate nodes]
    sd = math.sqrt(p * (1 - p))
    total_runs = 0
    for t in range(T):
        advance_frontier()
        front = {(D, X)}
        # drop regions absorbed by the frontier or lying behind it
        regions = [r for r in regions
                   if not front <= r[1] and max(n for n, _ in r[1]) > D]
        regions.sort(key=lambda r: r[0])
        allr = [[D, front]] + regions
        # drop any later region that contains an earlier region's set
        keep = []
        for r in allr:
            if any(q[1] <= r[1] for q in keep):
                continue
            keep.append(r)
        allr = keep
        budget = B
        torun = []
        for r in allr:
            need = [nd for nd in r[1] if nd not in cache]
            if len(need) <= budget:
                torun += need; budget -= len(need)
        # spawn new regions ahead of small-set regions with room ahead
        new = []
        for i, r in enumerate(allr):
            if budget <= 0:
                break
            if len(r[1]) > 4:
                continue
            dmax = max(n for n, _ in r[1])
            a = dmax + g
            nxt_anchor = allr[i + 1][0] if i + 1 < len(allr) else math.inf
            if nxt_anchor <= a + g:
                continue
            proj = [s + (a - n) * p for n, s in r[1]]
            lo = math.floor(min(proj) - c * sd * math.sqrt(g))
            hi = math.ceil(max(proj) + c * sd * math.sqrt(g))
            band = {(a, s) for s in range(lo, hi + 1)}
            if len(band) <= budget:
                torun += sorted(band); budget -= len(band)
                new.append([a, band])
        for nd in torun:
            if nd not in cache:
                cache[nd] = 1 if rng.random() < p else 0
                total_runs += 1
        # update candidate sets: walk each candidate forward through the cache
        for r in allr[1:] + new:
            r[1] = {walk(nd) for nd in r[1]}
        regions = allr[1:] + new
    advance_frontier()
    return D / T, total_runs / T

if __name__ == "__main__":
    print("Part 1: finite class, state = last outcome, p = 1/2, B = 2, U(2) = 1.5")
    for gap in (10, 100, 1000):
        r = sum(run_finite_two_state(200000, gap, s) for s in range(3)) / 3
        print(f"  gap={gap:5d}  long-run speed = {r:.4f}")
    print("Part 2: k=1 count class, p = 1/2; U(B) = non-caching upper bound")
    U = {10: 4.56, 100: 20.56, 1000: 94.28}
    for B in (10, 100, 1000):
        best = None
        for g in (4, 8, 16, 32):
            for c in (2.0, 3.0):
                T = 4000 if B < 1000 else 2000
                v, runs = run_count(B, T, g, c, seed=1)
                if best is None or v > best[0]:
                    best = (v, g, c, runs)
        v, g, c, runs = best
        print(f"  B={B:5d}  U(B)={U[B]:7.2f}  caching speed={v:8.2f}  speed/B={v/B:.3f}"
              f"  speed/U={v/U[B]:.2f}  (g={g}, c={c}, runs/period={runs:.0f})")
        sys.stdout.flush()
