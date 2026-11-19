"""Integer checks of projection, concentration normalization and source multiplicity."""
from collections import Counter
from math import gcd, isqrt


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def mobius_sieve(n):
    mu = [1] * (n + 1)
    for k in range(2, n + 1):
        mu[k] = -sum(mu[d] for d in divisors(k)[:-1])
    return mu


def least_factors(n):
    least = list(range(n + 1))
    for p in range(2, isqrt(n) + 1):
        if least[p] == p:
            for k in range(p * p, n + 1, p):
                if least[k] == k:
                    least[k] = p
    return least


def check_projection():
    n, maximum = 8192, 180
    least = least_factors(n)
    prime = [x >= 2 and least[x] == x for x in range(n + 1)]
    batch = []
    for mode in range(3):
        sequence = []
        for x in range(n // 4, n // 2):
            y = n - x
            chen = prime[y] or (prime[y // least[y]] and y != least[y] ** 2)
            value = [int(prime[x] and chen),
                     int(prime[x] and prime[y]),
                     int(prime[x]) * (1 if chen else -1)][mode]
            if value:
                sequence.append((x, value))
        batch.append(sequence)
    mu = mobius_sieve(maximum)
    checked = 0
    for sequence in batch:
        counts = {}
        energy = {}
        for q in range(1, maximum + 1):
            table = [0] * q
            for x, value in sequence:
                table[x % q] += value
            counts[q] = table
            # Primitive Fourier energy via the divisor formula for Ramanujan sums.
            energy[q] = sum(mu[q // d] * d * sum(v * v for v in counts[d])
                            for d in divisors(q))
            assert energy[q] >= 0
            for cutoff in (2, 3, 5, 11, 19):
                rough, h = q, 1
                while rough > 1 and least[rough] <= cutoff:
                    h *= least[rough]
                    rough //= least[rough]
                numerator = sum((q * v - h * counts[h][a % h]) ** 2
                                for a, v in enumerate(table))
                assert numerator == q * sum(energy[d] for d in divisors(q) if h % d)
                checked += 1
    return checked


def check_capacity():
    n = 100_000
    least = least_factors(100)
    occupied = 0
    for r in range(11, 100):
        if least[r] != r:
            continue
        q = 210 * (r - 1)
        assert gcd(q, r) == 1
        table = Counter((n - r * m) % q for m in range(1, n // r + 1))
        assert max(table.values()) <= (n + r * q - 1) // (r * q)
        occupied += len(table)
    return occupied


if __name__ == "__main__":
    print("Exact Fourier projection identities:", check_projection())
    print("Occupied unrestricted source classes checked:", check_capacity())
