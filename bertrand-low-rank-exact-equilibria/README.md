# Bertrand networks: exact equilibria with low-rank market weights

**Result.** For a symmetric shared-market matrix of rank r on n sellers, each achievable equilibrium revenue vector has a reciprocal-affine representative with at most Σₖ₌₀ʳ binom(n,k) common price intervals. Thus the interval count is polynomial for fixed rank. For a weighted blow-up with K independent classes, the bound is (n−K+1)2^K. For complete bipartite networks with a positive product-form cross block, the sharper bound is n. If normalized captive weights are distinct within each part, every equilibrium of that subclass already obeys the bound.

These are partial results on the open structural questions in [Hajiaghayi–Shin, §10](https://arxiv.org/html/2611.22216v1#S10). The main theorem does not establish a polynomial interval bound at unrestricted rank, a polynomial-time exact algorithm, or finite boundaries for all equilibria on generic sparse graphs. The infinite-boundary star fixture has structurally zero peripheral captive masses; it is not a full-dimensional generic counterexample. This work builds on [Hajiaghayi–Shin, §7](https://arxiv.org/html/2611.22216v1#S7) and distinguishes the known [Babaioff–Lucier–Nisan equal-edge star result](https://arxiv.org/html/1304.6806#S7.SS1).

## Read and replay

- `LOW_RANK.md`: theorem, proof, quotient refinement and rational-input algorithmic corollary.
- `RANK_ONE_BIPARTITE.md`: sharper proof, nondegenerate cyclic example, and infinite-boundary star control.
- `INDEPENDENT_AUDIT.md`: independent proof review, including endpoint and atom preservation checks.
- `replay.cjs`: exact rational arithmetic endpoint checks of the two explicit fixtures. No external packages.

From this directory:

```sh
sha256sum -c SHA256SUMS
node replay.cjs
```

Expected output: `{"checks":12,"checks2":6,"alternatingDyadicMassIdentity":true}`.

The fixture replay does not substitute for the analytic proof. Neither the theorem nor the independent review is a Lean verification. No priority claim.
