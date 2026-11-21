"""Exact finite check of the parity formulas on normalized integer log weights."""

from itertools import combinations_with_replacement
from math import factorial, prod


def differences(logs):
    terms = [(sum(logs), 1)]
    for value in logs:
        terms += [(x - 2 * value, -sign) for x, sign in terms]
    return terms


def main():
    count = 0
    for k in range(1, 8):
        for logs in combinations_with_replacement(range(1, 6), k):
            terms = differences(logs)
            for degree in range(1, 8):
                if (k - degree) % 2:
                    continue
                lower = sum(sign * max(0, x) ** degree for x, sign in terms)
                full = sum(sign * x**degree for x, sign in terms)
                assert 2 * lower == full
                if k > degree:
                    assert lower == 0
                if k == degree:
                    assert full == 2**degree * factorial(degree) * prod(logs)
            if k == 4:
                l1, l2, l3, l4 = logs
                actual = sum(sign * max(0, x) for x, sign in terms)
                assert actual == -2 * min(2 * l1, max(0, l1 + l2 + l3 - l4))
            count += 1
    print(f"Verified parity and quartic kernels on {count} integer log vectors.")


if __name__ == "__main__":
    main()
