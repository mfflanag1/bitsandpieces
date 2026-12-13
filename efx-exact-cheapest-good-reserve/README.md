# Fixed-assignment EFX: the exact cheapest-good threshold

If a type is strictly positive and weakly cheapest for each agent, normalize it to one. For any fixed allocation of the other goods to highest normalized bidders, the result gives the exact minimum coin stock needed for EFX, a unique componentwise least award vector, and an allocation for every larger stock. All such allocations are fractionally Pareto optimal under this normalization. This is not the unrestricted three-type EFX+PO claim, and does not optimize over the initial tie split.

Scope, proof and references: `THEOREM.md`. Independent audit: `INDEPENDENT-REVIEW.md`.

```sh
sha256sum -c SHA256SUMS   # macOS: shasum -a 256 -c SHA256SUMS
node verify.cjs
node independent.cjs
```
No priority claim.

[Lean formalization and replay](lean/): exact stock, least awards, fractional Pareto optimality, and compressed surplus for the fixed assignment. Machine bit-runtime and tie optimization are outside scope.
