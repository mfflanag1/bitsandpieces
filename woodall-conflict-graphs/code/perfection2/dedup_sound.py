r"""Certify the dihedral quotient used by the P_9 decision.

P_9 was decided on one representative of each D_9 orbit of set partitions,
unlike P_7, which was also decided over all Bell(7) = 877 partitions.  The P_9
conclusion therefore needs two facts.

ORBIT ALGEBRA
  * ``canon_partition`` is idempotent and constant on each D_m orbit;
  * its fibres are exactly the D_m orbits, not unions of different orbits;
  * ``dedup_partitions`` selects exactly one member of every fibre.

STRUCTURAL EQUIVARIANCE
  A coordinate permutation phi(j) = s*j+t, s in {+1,-1}, induces a bijection
  on every ingredient of P_m:

  * W_i = {i-1,i} maps to W_{h(i)}, where
        h(i) = s*i+t+(1-s)/2 (mod m);
  * g-blocks map to g-blocks and remain a partition of Z_m;
  * profiles and admissible tails map by T -> phi(T);
  * phi(T \ cv) = phi(T) \ phi(cv), so heads and arcs commute with phi;
  * inclusion, hence down-sets and cut sizes, is preserved;
  * h preserves cyclic adjacency of the hole labels, hence the chord test.

Consequently the profile digraphs H_m are isomorphic, with the same tau and
the same condition-(B) verdict.  A feasible configuration for one partition
would map bijectively to a feasible configuration for every member of its
orbit.  This is the invariant the quotient needs.  Merely comparing SAT
variable or clause counts would not establish it: non-isomorphic formulas can
have identical counts.

The checks below exhaust the orbit algebra for m=7,9 and exhaust the primitive
finite identities behind the structural proof over every mask, group element,
window, and pair of hole labels.  They do not construct the large SAT instances.
"""

import hashlib
import json
import platform
from pathlib import Path
import sys

import pm_sat
from pm_enum import set_partitions


HERE = Path(__file__).resolve().parent
SOURCE_FILES = (Path(__file__).resolve(), HERE / "pm_sat.py", HERE / "pm_enum.py")


def require(condition, message):
    """A certificate gate that remains active under ``python -O``."""
    if not condition:
        raise AssertionError(message)


def sha256_file(path):
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def print_provenance():
    print(
        "certificate-header: "
        + json.dumps(
            {
                "argv": sys.argv,
                "platform": platform.platform(),
                "python": sys.version,
                "python_optimize": sys.flags.optimize,
                "source_sha256": {
                    path.name: sha256_file(path) for path in SOURCE_FILES
                },
            },
            sort_keys=True,
            separators=(",", ":"),
        ),
        flush=True,
    )


def part_key(blocks):
    return tuple(sorted(blocks))


def image_mask(m, mask, t, s):
    out = 0
    for j in range(m):
        if (mask >> j) & 1:
            out |= 1 << ((s * j + t) % m)
    return out


def image_partition(m, blocks, t, s):
    return part_key(image_mask(m, block, t, s) for block in blocks)


def hole_image(m, i, t, s):
    return (s * i + t + (1 - s) // 2) % m


def window(m, i):
    return (1 << ((i - 1) % m)) | (1 << i)


def adjacent(m, i, k):
    return (i - k) % m in (1, m - 1)


def verify_orbits(m):
    all_parts = [part_key(p) for p in set_partitions(m)]
    universe = set(all_parts)
    require(
        len(universe) == len(all_parts),
        "set-partition generator duplicated a partition",
    )

    fibres = {}
    for p in all_parts:
        c = pm_sat.canon_partition(m, p)
        fibres.setdefault(c, set()).add(p)

    for canonical, members in fibres.items():
        require(
            pm_sat.canon_partition(m, canonical) == canonical,
            "canonical form is not idempotent",
        )
        explicit_orbit = {
            image_partition(m, canonical, t, s)
            for t in range(m)
            for s in (1, -1)
        }
        require(explicit_orbit <= universe, "a dihedral image is not a partition")
        require(
            members == explicit_orbit,
            "a canonical fibre is not exactly one D_m orbit",
        )
        for p in members:
            for t in range(m):
                for s in (1, -1):
                    require(
                        pm_sat.canon_partition(
                            m, image_partition(m, p, t, s)
                        ) == canonical,
                        "canonical form is not constant on a dihedral orbit",
                    )

    representatives = [part_key(p) for p in pm_sat.dedup_partitions(m)]
    require(
        len(representatives) == len(set(representatives)) == len(fibres),
        "dedup_partitions did not select exactly one representative per fibre",
    )
    require(
        {pm_sat.canon_partition(m, p) for p in representatives} == set(fibres),
        "dedup_partitions omitted or added a canonical fibre",
    )

    print(
        f"m={m}: Bell={len(all_parts)}, D_m orbits={len(fibres)}, "
        "canonical fibres exact, one representative per orbit",
        flush=True,
    )


def verify_structure(m):
    full = (1 << m) - 1
    masks = range(full + 1)

    for t in range(m):
        for s in (1, -1):
            image = [image_mask(m, mask, t, s) for mask in masks]
            require(
                len(set(image)) == full + 1,
                "profile map is not bijective",
            )

            # Inclusion is the profile partial order.  The head identity then
            # proves that every admissible arc maps to an admissible arc and
            # that profile-digraph down-sets and their leaving arcs correspond.
            for tail in masks:
                for cv in masks:
                    if cv & ~tail:
                        continue
                    require(
                        image[cv] & ~image[tail] == 0,
                        "coordinate image does not preserve inclusion",
                    )
                    require(
                        image[tail & ~cv] == (image[tail] & ~image[cv]),
                        "coordinate image does not commute with taking heads",
                    )

            for i in range(m):
                hi = hole_image(m, i, t, s)
                require(
                    image[window(m, i)] == window(m, hi),
                    "a hole window did not map to its claimed hole window",
                )
                for k in range(m):
                    hk = hole_image(m, k, t, s)
                    require(
                        adjacent(m, i, k) == adjacent(m, hi, hk),
                        "hole-label adjacency was not preserved",
                    )

    print(
        f"m={m}: profile/head identities, hole windows, and chord adjacency "
        "are D_m-equivariant",
        flush=True,
    )


def main():
    print_provenance()
    for modulus in (7, 9):
        verify_orbits(modulus)
        verify_structure(modulus)

    print("D_7/D_9 quotient certification: PASS", flush=True)


if __name__ == "__main__":
    main()
