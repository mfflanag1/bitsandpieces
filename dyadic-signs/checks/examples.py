"""Exact checks of the small examples quoted in the manuscript."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from merge_check import is_prime, transport, sqfree_part_is

def admissible(Sneg, k):
    """h = -1 exactly at primes in Sneg; check h(x) = h(N-x) for odd x via multiples."""
    N = 1 << k
    neg = set()
    # odd x < N with odd total S-valuation; S elements here all exceed N^(1/2)
    for s in Sneg:
        for c in range(1, N // s + 1, 2):
            x = c * s
            if x < N:
                neg ^= {x}
    return all((N - x) in neg for x in neg), sorted(neg)

# k = 5: h(13) = h(19) = -1
print("k=5 {13,19}:", admissible([13, 19], 5))
# k = 12: {839, 1579, 3257}
print("k=12 {839,1579,3257}:", admissible([839, 1579, 3257], 12))
# six-prime configuration at k = 28
k = 28; N = 1 << k
for p in (41813479, 41889709):
    assert 7 * N < 45 * p and 25 * p < 4 * N and (N - p) % 3 == 0
    S = [p, (N - p) // 3, (2 * N + p) // 3, N - 3 * p, N - 5 * p, 15 * p - 2 * N]
    assert all(is_prime(q) for q in S) and len(set(S)) == 6
    assert min(S) ** 2 > N
    ok, neg = admissible(S, k)
    print("k=28 six-prime config p =", p, "p/N =", round(p / N, 4), "admissible:", ok, "negative set size", len(neg))
# transport of the base rows to k = 4, 5
print("base rows at k=4:", transport((1, 7), 2), transport((3, 5), 2))
print("base rows at k=5:", transport((1, 7), 3), transport((3, 5), 3))
