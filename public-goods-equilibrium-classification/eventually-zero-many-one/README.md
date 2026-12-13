# Finite public-goods games: many-one completeness

For every fixed eventually-zero nonmonotone best-response pattern, the nontrivial pure Nash equilibrium problem on finite simple undirected graphs is NP-complete under polynomial many-one reductions. The new reductions cover leading-one patterns whose finite one support is not difference-closed and difference-closed supports with spacing at least three. The leading-zero and truncated even cases are precisely credited to their already published many-one proofs. All leading-one cases are hard on bounded-degree graphs (with a bound depending on the fixed response).

```sh
sha256sum -c SHA256SUMS
node replay.cjs
```

The exact replay checks 112 neutral-guard rows, 112 actual graph/source assignments on seven response patterns, and 18 boundary rows of the published +2 shift. See PROOF.md for the universal argument; these fixtures do not claim exhaustive coverage of patterns. This is a separate finite-case reduction-type upgrade, not a replacement for any earlier classification package.
