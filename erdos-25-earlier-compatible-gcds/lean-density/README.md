# Erdős #25: bounded earlier-compatible-gcd density in Lean

A formal proof of the uniform approximation, natural density, and logarithmic
complement density for Bits and Pieces'
[published earlier-compatible-gcd partial theorem](https://github.com/mfflanag1/bitsandpieces/blob/main/erdos-25-earlier-compatible-gcds/THEOREM.md)
(source Git blob `071e7449bc46bef4ab39b66d67f48262652c5fdc`). Not a solution to
unrestricted Erdős #25. The nine natural-density proof sources are copied
byte-for-byte from the frozen natural-density archive (SHA-256
`3767888e67ab46d7cb4f4f8005caff18a488d9be0f08c64d6cfabc7d02114e70`).
None of the existing archives were modified.

## Main statements

Input consists of natural-valued q and a, an arbitrary set I of natural
indices, positive moduli, and a bound K on distinct nontrivial gcds with
compatible earlier rows. Natural congruence needs no representative
normalization. Neither distinct pairs nor numerical modulus order is
assumed. β denotes the real supremum of actual periodic residue footprint
fractions of finite subfamilies; equality with an independently defined
profinite Haar measure is not formalized here.

- `EarlierGCD.uniform_approximation`: for every ε>0 a finite S⊆I leaves
  missed fraction <ε at every positive cutoff X, for the actual delayed
  deletion union (positive n≤X, n≥q_i, and the supplied congruence).
- `EarlierGCD.ordered_gcd_natural_density`: the deletion fraction tends to β.
- `EarlierGCD.ordered_gcd_complement_natural_density`: the complementary
  fraction tends to 1−β.
- `EarlierGCD.natural_density_implies_log_density`: for any predicate E on
  positive natural indices, if count(E∩[1,X])/X tends to d, then the sum
  of 1/n over n∈E∩[1,X], divided by the **actual natural logarithm log X**,
  tends to d. The stronger real-sequence statement is also available as
  `EarlierGCD.tendsto_log_weighted_of_cesaro`.
- `EarlierGCD.ordered_gcd_complement_log_density`: the preceding exact
  logarithmic density for the complement is 1−β under the same ordered
  compatible gcd hypothesis.

The proof uses finite CRT for the rough tail, uniform finite witnesses
for each cutoff, finite overlapping anchor covers, affine gcd-budget
descent and strong induction; no Haar product or zero–one theorem is needed.
The general logarithmic implication uses discrete Abel summation and
elementary log inequalities for harmonic sums. It is stated using this
package's own definitions, not a claimed integration with any other
repository. No included theorem is a finite-regression inference.

## Replay

Use the pinned Lean toolchain and Mathlib manifest. Run `./replay.sh`; a
fresh online workspace can use `lake exe cache get` first. Recorded
verification linked only the exact cached third-party dependencies,
freshly built all ten local modules from extraction, and kernel-replayed
each separately. No dependency object is included.
