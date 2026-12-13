# Exact cheapest-good reserve for a fixed assignment (Lean)

This package formalizes the mathematical result of [the pinned Bits and Pieces note](https://github.com/mfflanag1/bitsandpieces/blob/c79903684fd25aead69794431b414fdfe5cad09e/efx-exact-cheapest-good-reserve/THEOREM.md). It is formal verification of the published result, not a resolution of unrestricted EFX+PO or a novelty claim.

## Checked statements

- `BitsAndPieces.EFXReserve.exact_raw_reserve` and `unique_raw_least`: with a nonempty finite agent set, finite additive physical noncoin copies, and a coin type strictly positive and weakly cheapest for every agent, fix each noncoin copy at any highest normalized bidder. There is a unique componentwise least EFX award vector. A nonnegative integer total stock is EFX-feasible exactly when it is at least the sum of that vector. EFX uses literal comparisons after deleting each noncoin item or one coin when present. The original, non-normalized utilities are part of the checked formulation.
- `raw_fractionally_pareto_optimal`: every coin allocation under that same fixed assignment is fractionally Pareto optimal, even if the coin allocation is not EFX. The checked normalized-welfare maximum excludes any strictly improving fractional reallocation, even allowing unused supply.
- `efx_pressure_iff`, `close_edge`, and `batch_raw_stock_threshold`: the clipped ceiling constraints agree with literal EFX, including empty bundles and the transition from zero coins. There are no positive active cycles by a checked potential argument; exact closure requires only n−1 simultaneous max-plus rounds (or fewer if already at a fixed point). At most n+1 passes from zero over the active source set compute the componentwise least vector. This fixes the tie allocation as in the paper.
- `binaryCut_correct`, `binaryCut_evaluations`, and `compressed_surplus`: threshold search is correct and uses at most r Boolean evaluations for an initial interval of width at most 2^r. The priority formula awards all priorities below the cut in bulk, then picks the remaining awards from the single next-priority slab (strictly fewer than n), with ordering verified and exact stock plus EFX checked. The sorted subset is characterized mathematically; no implementation-specific sorting or machine bit-runtime is certified.
- `Control.control_exact_threshold`: the note's first two-agent example has threshold exactly one coin, with an explicit one-coin EFX vector and a zero-coin violation. This is only a regression fixture; the universal proof does not depend on it.

The scope does not optimize over tie splits or welfare weights. Feasible **total** stocks are upward closed, not arbitrary componentwise increases. Finite tokens represent physical noncoin copies, whatever their types. The algorithm proofs certify exact phase/round counts and binary-search evaluation counts, not a machine runtime for encoded copy multiplicities or rational arithmetic.

## Replay

Lean 4.32.2 (compiler commit f3b06c705e6c85f5314019d5d3baab0fec5b580c) and Mathlib revision 905b95818eb32af7874a58b427f50c1711a5e96c. The dependency lock is included. In a clean extraction:

```sh
sha256sum -c SHA256SUMS
lake exe cache get Mathlib.Tactic
bash replay.sh
```

On macOS, `shasum -a 256 -c SHA256SUMS` also verifies the manifest. The recorded run uses already cached pinned dependencies but a fresh local project build, followed by named axiom checks and a separate kernel replay of every new module. Main results use only the usual Lean axioms propext, Classical.choice, and Quot.sound; binary search has no Classical.choice dependency. See VERIFICATION.txt and NEW_MODULES.txt. Source code follows the repository's MIT default.

