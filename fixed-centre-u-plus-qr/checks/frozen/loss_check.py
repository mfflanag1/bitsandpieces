"""Upper-bound positive weights on every three-or-more-prime simplex.

Usage: python3 loss_check.py . All rounding in the proof is outward.
"""
from itertools import combinations
from math import factorial
from pathlib import Path

GRID = 800
SCALE = 10**17
WEIGHT_UNIT = 100_000
DISPLAY_UNIT = 10**9


def read_weights():
    weights = {}
    source = Path(__file__).with_name("weights.txt")
    for line in source.read_text().splitlines():
        order, *bins, value = map(int, line.split())
        key = tuple(bins)
        assert 1 <= order <= 4 and len(key) == order
        assert list(key) == sorted(key) and all(0 <= b <= 14 for b in key)
        assert sum(32 + 23*(b+1) for b in key) < GRID//2
        assert value and key not in weights
        weights[key] = value
    return weights


def eulerian_rows(nmax):
    # entries of row n are the Eulerian numbers A(n,0), ..., A(n,n-1).
    rows = [[], [1]]
    for n in range(2, nmax+1):
        prev = rows[n-1]
        rows.append([(j+1)*(prev[j] if j < n-1 else 0)
                     + (n-j)*(prev[j-1] if j else 0) for j in range(n)])
    return rows


def append_exponent(poly, first, last, repeats):
    """Majorize convolution with sum(t^i/i) for first<=i<last, divided by repeats."""
    offset, values = poly
    out_offset = offset+first
    size = min(GRID-out_offset, len(values)+last-first-1)
    result = [0]*size
    for i in range(first, min(last, GRID-offset)):
        denominator = repeats*i
        start = i-first
        for k in range(min(len(values), size-start)):
            result[start+k] += (values[k]+denominator-1)//denominator
    return out_offset, result


def certify():
    weights = read_weights()
    cells = eulerian_rows(25)
    charged = [0]*26
    visited = positive = 0
    expected = 79_151_623

    def visit(bins, poly, active_penalty):
        nonlocal visited, positive
        visited += 1
        order = len(bins)
        offset, values = poly
        if order >= 3 and active_penalty < WEIGHT_UNIT:
            if offset+len(values)-1 >= GRID-order+1:
                positive += 1
                slice_sum = 0
                for gap in range(1, order):
                    idx = GRID-gap-offset
                    if 0 <= idx < len(values):
                        slice_sum += cells[order-1][gap-1]*values[idx]
                charged[order] += GRID*(WEIGHT_UNIT-active_penalty)*slice_sum
        for b in range(bins[-1] if bins else 0, 16):
            first = 32+23*b
            if offset+first >= GRID:
                break
            last = GRID if b == 15 else first+23
            repeats = 1+bins.count(b)
            extra = 0
            for prior in range(min(3, order)+1):
                extra += sum(weights.get(using+(b,), 0) for using in combinations(bins, prior))
            visit(bins+(b,), append_exponent(poly, first, last, repeats), active_penalty+extra)

    visit((), (0, [SCALE]), 0)
    upper = []
    for j in range(3, 26):
        denominator = factorial(j-1)*WEIGHT_UNIT*SCALE
        upper.append((DISPLAY_UNIT*charged[j]+denominator-1)//denominator)
    assert (visited, positive) == (30_668, 8_905)
    assert sum(upper) == expected
    print(f"Certified switched loss <= {sum(upper)}/{DISPLAY_UNIT}")
    print(f"Coarse multisets {visited}; positive, possibly contributing multisets {positive}")
    return upper


if __name__ == "__main__":
    print("By factor count, 3 through 25:", certify())
