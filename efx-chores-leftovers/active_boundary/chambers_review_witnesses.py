"""Check each sharp fixed-allocation boundary construction with exact arithmetic."""

from fractions import Fraction
from math import gcd


def construction(n, m, p, q):
    """Return recipients and costs per item, expressed as cheap-expensive flags."""
    minimum = 1 + p + (n - 1) * q
    assert n >= 3 and m >= minimum and p > 2 * q
    rounds, tail = divmod(m - minimum, n)
    recipients = [0] * (p + 1)
    for agent in range(1, n):
        recipients.extend([agent] * q)
    for spare in range(tail):
        recipients.append(2 + spare % (n - 2))
    expensive = [[recipient != observer for observer in range(n)]
                 for recipient in recipients]
    for _ in range(rounds):
        for agent in range(n):
            recipients.append(agent)
            expensive.append([False] * n)
    assert len(recipients) == m
    return recipients, expensive


def is_efx(n, allocation, expensive, ratio):
    """Use every owned-item deletion and every rival's bundle as seen by that owner."""
    p, q = ratio.as_integer_ratio()
    for i in range(n):
        costs = [p if flags[i] else q for flags in expensive]
        sums = [0] * n
        for owner, cost in zip(allocation, costs):
            sums[owner] += cost
        for owner, cost in zip(allocation, costs):
            if owner == i and any(sums[i] - cost > sums[j] for j in range(n) if j != i):
                return False
    return True


def verify(n_max=7, m_max=18):
    total = 0
    for n in range(3, n_max + 1):
        by_m = {}
        for m in range(1, m_max + 1):
            count = 0
            for p in range(1, m):
                for q in range(1, m):
                    if gcd(p, q) != 1 or p <= 2*q or 1+p+(n-1)*q > m:
                        continue
                    allocation, expensive = construction(n, m, p, q)
                    root = Fraction(p, q)
                    step = (root-2)/2
                    states = [is_efx(n, allocation, expensive, r)
                              for r in (root-step, root, root+step)]
                    assert states == [False, True, True], (n, m, root, states)
                    count += 1
            if count:
                by_m[m] = count
            total += count
        print("n =", n, "number of boundary witnesses per m =", by_m)
    print("Certified by exact evaluation:", total, "constructed witnesses,", 3*total, "EFX checks")


if __name__ == "__main__":
    verify()
