"""Integer enclosures for the signed linear-sieve divisor integrals in DIRECT.md."""

from collections import Counter
from functools import cache
from math import factorial, prod
from pathlib import Path
import argparse

FUNCTION_SCALE = 10**14
OUTPUT_SCALE = 10**12
WEIGHT_SCALE = 10**5
PACK_BYTES = 32


def ceildiv(x, y):
    return -(-x // y)


def read_weights():
    table = {}
    for row in Path(__file__).with_name("weights.txt").read_text().splitlines():
        if not row.strip() or row.startswith("#"):
            continue
        values = tuple(map(int, row.split()))
        order, bins, weight = values[0], values[1:-1], values[-1]
        assert 1 <= order <= 4 and len(bins) == order
        assert tuple(sorted(bins)) == bins and all(0 <= j < 16 for j in bins)
        assert bins not in table and weight
        assert sum(32 + 23 * (j + 1) for j in bins) < 400
        table[bins] = weight
    assert Counter(map(len, table)) == {1: 14, 2: 37, 3: 53, 4: 28}
    # Bin 16 is the entire part above the marked range. Unlisted weights are 0.
    for i in range(17):
        assert table.get((i,), 0) >= 0
        for j in range(i, 17):
            assert table.get((i,), 0) + table.get((j,), 0) + table.get((i, j), 0) >= 0
    return table


def delay_enclosures(mesh):
    resolution = 32 * mesh
    last = 400 * mesh
    upper_lo = [FUNCTION_SCALE] * (last + 1)
    upper_hi = upper_lo.copy()
    lower_lo = [0] * (last + 1)
    lower_hi = lower_lo.copy()
    for i in range(2 * resolution + 1, last + 1):
        j = i - resolution
        lower_lo[i] = lower_lo[i - 1] + upper_lo[j - 1] // j
        lower_hi[i] = lower_hi[i - 1] + ceildiv(upper_hi[j], j - 1)
        if i > 3 * resolution:
            upper_lo[i] = upper_lo[i - 1] + lower_lo[j - 1] // j
            upper_hi[i] = upper_hi[i - 1] + ceildiv(lower_hi[j], j - 1)
    return (upper_lo, upper_hi), (lower_lo, lower_hi)


@cache
def packed_cell_masses(mesh, exponent_bin, upper):
    # Each cell in units of 1/(800*mesh) is [left, left+23].
    digits = bytearray()
    mass_sum = 0
    for i in range(mesh):
        left = (32 + 23 * exponent_bin) * mesh + 23 * i
        right = left + 23
        if upper:
            mass = ceildiv(FUNCTION_SCALE * 23 * (left + right), 2 * left * right)
        else:
            mass = FUNCTION_SCALE * 46 // (left + right)
        digits.extend(mass.to_bytes(PACK_BYTES, "little"))
        mass_sum += mass
    assert mass_sum <= FUNCTION_SCALE
    return int.from_bytes(digits, "little")


def box_enclosure(mesh, bins, kernel_bounds):
    order = len(bins)
    first_tick = sum((32 + 23 * j) * mesh for j in bins)
    symmetry = prod(factorial(c) for c in Counter(bins).values())
    denominator = FUNCTION_SCALE ** (order + 1) * symmetry
    size = order * (mesh - 1) + 1
    val_lo, val_hi = kernel_bounds
    bounds = []
    for upper in (False, True):
        packed = prod(packed_cell_masses(mesh, j, upper) for j in bins)
        digits = packed.to_bytes(size * PACK_BYTES, "little")
        total = 0
        for i in range(size):
            # s_lo and s_hi give the indices of the extreme residual levels.
            s_lo = 400 * mesh - first_tick - 23 * (i + order)
            s_hi = s_lo + 23 * order
            assert s_lo > 0
            if upper:
                kernel = ceildiv(val_hi[s_hi] * 400 * mesh, s_lo)
            else:
                kernel = val_lo[s_lo] * 400 * mesh // s_hi
            offset = i * PACK_BYTES
            mass = int.from_bytes(digits[offset:offset + PACK_BYTES], "little")
            total += mass * kernel
        scaled = total * OUTPUT_SCALE
        bounds.append(ceildiv(scaled, denominator) if upper else scaled // denominator)
    return bounds


def check(mesh):
    assert mesh > 0 and FUNCTION_SCALE**4 < 1 << (8 * PACK_BYTES)
    upper_sieve, lower_sieve = delay_enclosures(mesh)
    lo = lower_sieve[0][-1] * OUTPUT_SCALE // FUNCTION_SCALE
    hi = ceildiv(lower_sieve[1][-1] * OUTPUT_SCALE, FUNCTION_SCALE)
    print("Base numerator bounds", lo, hi)
    for bins, weight in read_weights().items():
        enclosure = upper_sieve if weight > 0 else lower_sieve
        lower, upper = box_enclosure(mesh, bins, enclosure)
        if weight > 0:
            lo -= ceildiv(weight * upper, WEIGHT_SCALE)
            hi -= weight * lower // WEIGHT_SCALE
        else:
            lo += -weight * lower // WEIGHT_SCALE
            hi += ceildiv(-weight * upper, WEIGHT_SCALE)
    print("Direct numerator bounds", lo, hi, "denominator", OUTPUT_SCALE)
    if mesh == 512:
        assert (lo, hi) == (169436740306, 175340168998)
    return lo, hi


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mesh", nargs="?", type=int, default=512)
    check(parser.parse_args().mesh)
