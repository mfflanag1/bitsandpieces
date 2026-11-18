"""Back-of-envelope U(B) (Prop. G(i) upper bound = sum of B largest reach probabilities)
for binary outcomes with pass probability p, tree class vs 1-count class, plus the tree
asymptotic (ln B + ln H)/H + H2/(2H^2). Usage: python3 speed_envelope.py p"""
import heapq, math, sys
p = float(sys.argv[1]) if len(sys.argv) > 1 else 0.11
qq = 1 - p
H = -(p * math.log(p) + qq * math.log(qq)); H2 = p * math.log(p) ** 2 + qq * math.log(qq) ** 2

def U_tree(B):
    # nodes = binary strings; reach prob p^j q^(n-j). Best-first over (n, j) with multiplicity C(n,j).
    heap = [(-1.0, 0, 0)]; seen = {(0, 0)}; left = B; tot = 0.0
    while left > 0 and heap:
        negpr, n, j = heapq.heappop(heap); pr = -negpr
        take = min(left, math.comb(n, j)); tot += take * pr; left -= take
        for (n2, j2) in ((n + 1, j), (n + 1, j + 1)):
            if (n2, j2) not in seen:
                seen.add((n2, j2)); heapq.heappush(heap, (-(p ** j2) * qq ** (n2 - j2), n2, j2))
    return tot

def U_count(B):
    heap = [(-1.0, 0, 0)]; seen = {(0, 0)}; tot = 0.0
    for _ in range(B):
        negpr, n, j = heapq.heappop(heap); tot += -negpr
        for (n2, j2) in ((n + 1, j), (n + 1, j + 1)):
            if (n2, j2) not in seen:
                seen.add((n2, j2)); heapq.heappush(heap, (-math.comb(n2, j2) * p ** j2 * qq ** (n2 - j2), n2, j2))
    return tot

print(f"p={p} H={H:.3f} nats")
print(f"{'B':>5} {'U_tree':>8} {'asym':>8} {'U_count':>8} {'B/2':>6}")
for B in (1, 2, 4, 8, 16, 32, 64, 128, 256):
    asym = (math.log(B) + math.log(H)) / H + H2 / (2 * H * H)
    print(f"{B:5d} {U_tree(B):8.2f} {asym:8.2f} {U_count(B):8.2f} {B/2:6.1f}")
