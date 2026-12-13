# O1: full ordinary-OBDD ratio theorem in Lean

This project formalizes Maxwell Flanagan's [published analytic proof](https://github.com/mfflanag1/bitsandpieces/blob/a88aa9c110491774f28f8e3f8e05db63e64eaaea/missing-primitive-lemma-O1/O1-all-dimensions.md), on top of the three published small-budget modules at dc201a4. It is a Lean formalization, not a separate novelty claim.

## Main statement

`O1Unfolding.CanonicalPresentation.lemma_O1_unrestricted` proves for every Boolean function f on n ≥ 3 coordinates that minimum D and B exist and

    D/B ≤ (2^n − 1)/(2n − 1), with equality iff f is parity or its complement.

D counts internal queries of a minimum binary decision tree. Different branches can use different orders, and repeated queries are allowed. Their elimination preserves semantics and cannot increase size, so the read-once and unrestricted minima are proved equal.

B is minimized over all finite ordinary reduced OBDD presentations of f and all variable permutations. Count only reachable internal keys. The model has canonical terminals, distinct children at each reachable branch, unique labels among reachable keys, increasing query indices in the chosen order, and finite rank. Finite keys are types in Lean's Type 0. Skipped levels are allowed; complemented edges are not. Both parity and complement attain the bound with B = 2n−1.

For nonconstant f, `positive_size_of_not_constant` gives B > 0. As in the analytic statement, constants have D = B = 0 and ratio 0, using Lean's totalized rational division. The theorem includes all inessential-variable cases. Its finite truth-table key type supplies a generic presentation witness without an empirical finite search.

## Full-theorem modules

- `O1ParityLargeBudget`: monochromatic-edge pruning, exact characterization of full minimum trees, large-budget ratio arithmetic.
- `O1ParityOBDD`: exact parity/complement OBDD size and witnesses; three-variable small budgets and all-essential ratio.
- `O1CanonicalEssentials`: semantic injectivity of fully reduced diagrams and exact identification of essential coordinates.
- `O1CoordinateTreeTransport`: invariance of the minimum tree size under coordinate restriction.
- `O1EssentialCompression`: compressed OBDD preserves evaluation, full reduction, order and reachable count; all low essential dimensions and variable permutations; minimum over attainable sizes.
- `O1CanonicalPresentation`: generic finite fully reduced presentation via residual functions and the least essential query; unconditional theorem.
- `O1UnrestrictedTree`: exact equivalence of unrestricted and read-once decision tree minima; final theorem above.

## Reproduce

Lean v4.32.2, Mathlib commit `905b95818eb32af7874a58b427f50c1711a5e96c`. Verify checksums with `sha256sum -c SHA256SUMS` (macOS: `shasum -a 256 -c SHA256SUMS`). Run the following from this directory.

```sh
lake exe cache get Mathlib.Tactic Mathlib.Data.Nat.Fib.Basic
lake build O1UnrestrictedTree
for mod in O1ParityLargeBudget O1ParityOBDD O1CanonicalEssentials O1CoordinateTreeTransport O1EssentialCompression O1CanonicalPresentation O1UnrestrictedTree; do
  lake env lean "$mod.lean"
  LEAN_NUM_THREADS=1 lake env leanchecker --verbose "$mod"
done
```

`FULL-VERIFICATION.txt` records a fresh extracted-source build and the separate local-module replays using pinned cached Mathlib. This is not a Mathlib audit. Named theorem audits report only `propext`, `Classical.choice`, and `Quot.sound` or subsets. No `sorry`, added `axiom`, or `native_decide`. The earlier [small-budget notes](SMALL-BUDGET.md) and their source files are retained.

