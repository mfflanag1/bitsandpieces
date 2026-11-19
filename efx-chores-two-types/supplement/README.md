# Supplementary material: EFX for indivisible chores with two agent types and two costs

Verification programs for the computational checks described in the article.
The proofs in the article do not depend on these programs. Released under the MIT License (`LICENSE`).

## Contents

- `verification/g3_allocate.py`: the construction as an allocator
- `verification/g3_full_check.py`: complete allocations on a grid of instances, checked against every single-chore deletion
- `verification/g3_review_boundaries.py`: exact rational ratios on either side of selected ties
- `verification/g3_mixed_check.py`: mixed-bundle construction over continuous ratio intervals
- `verification/g3_proof_review.py`: symbolic audit of the mixed-bundle lemma (uses libisl), with a negative control
- `verification/G3MixedCover.lean`: Lean 4 proof of the integer capacity cover and the local deletion inequalities
- `verification/g3_mixed.py`, `g3_small_residue.py`, `g3_stress.py`: construction routines imported by the checks

## Reproduction

Python 3 with its standard library, except for the symbolic audit, which also needs libisl.
Lean 4.32.1 with its standard library for the Lean file. Run from this directory:

    python3 verification/g3_allocate.py 5 2 5 9 1 0 3
    python3 verification/g3_full_check.py
    python3 verification/g3_review_boundaries.py
    python3 verification/g3_mixed_check.py
    python3 verification/g3_proof_review.py
    lean verification/G3MixedCover.lean

The allocator takes the two population sizes, then the counts of H, X, Y and D, then the cost ratio
as an integer or fraction. The first command reproduces the seven-agent example of Section 2.

`SHA256SUMS` lists the hash of every other file.
