# The six- and seven-vertex boundary of the dense connectivity tier

**Result.** For six or seven vertices, every graph whose complement has maximum degree at most two and no 4-cycle has the following exact two-agent price of connectivity, for arbitrary nonnegative real additive valuations. Here (2,k)-linked means every two disjoint terminal sets of sizes 2 and k can be put on opposite sides of a connected bipartition.

| Complement / linkedness | n=6 | n=7 |
|---|---:|---:|
| Empty complement | 1 (one type) | 1 (one type) |
| Nonempty matching complement | 8/7 (three types) | 10/9 (three types) |
| Nonmatching and (2,n−4)-linked | 6/5 (eight types) | 8/7 (17 types) |
| Not (2,n−4)-linked | 4/3 (five types) | 6/5 (four types) |

Thus the all-orders dense-tier hand result, which starts at n=8, also has the same exact ratio (2n−6)/(2n−7) on the *actual linkedness tier* at n=6 and n=7. The complement criterion alone does not identify that tier below n=8. For instance, the complement cycle C7 has price 6/5, not 8/7; it is not (2,3)-linked. The other three seven-vertex exceptional complements are P7, P3+P4, and C3+P4. This is not a counterexample to the claimed linkedness tier and is distinct from the original eight-vertex OP-68 counterexample.

## Coverage and argument

A simple graph with the complement restrictions is connected even after removing one vertex: any induced original subgraph on at least four vertices is connected, since a disconnected split requires either three missing cross-edges at one vertex or a missing 4-cycle. The allowed complements are disjoint unions of paths and cycles, with no cycle of length four; singletons count as paths. For n=6,7, any (2,n−4)-linked graph must satisfy these complement restrictions: degree ≥3 blocks a size-two pair with its only two spare vertices, and a complement 4-cycle blocks a pair across the original edges induced by that cycle. The converse need not hold because the opposing terminal set can be smaller than four.

The checker lists all component-size multisets, builds their graphs, and explicitly checks all pairs of disjoint terminal sets against all connected cuts. An independent labeled enumerator traverses every edge set with the degree and 4-cycle pruning and confirms the same set of component types. It covers 1,768 labeled complement graphs on six vertices and 14,956 on seven. For each class, the checker finds the inclusion-maximal complements by attempting every single complement-edge addition; these yield the edge-minimal original graphs. Adding original edges can only improve a connected maximin share, so the upper certificates need only cover those representatives.

The complete graph row is immediate. For matching complements we use [Bei, Igarashi, Lu and Suksompong, Theorem 3.11](https://arxiv.org/pdf/1908.05433#page=11). For the last six-vertex row we use the biconnected 4/3 upper bound (Theorem 3.4 in the same paper). The other upper bounds are covered by eight frozen certificate treesets. Every disconnected root cut is checked directly, without orbit reduction.

For an upper bound M/T, normalize the weights of both sides of an ordinary optimal cut to M, decreasing larger-side weights before the scaling. A connected ordinary cut already works. In each disconnected root, suppose every connected cut has a side strictly below T. Every binary-tree branch checks a true connected cut and follows one of its two sides as low. Each leaf’s nonnegative integer coefficients on low sides yield vertex coefficients c(v), and the checker verifies
`M * (min c on root side 1 + min c on root side 2) >= T * sum of coefficients`.
This contradicts the asserted strict bounds, since each side has weight M. Arithmetic is exact BigInt; the generator’s numerical LP is never part of the replay or trusted.

For each nonmatching type the checker finds a failing terminal pair (2,k), and runs an exact lower witness using Proposition 3.9’s weights: k on the two first terminals, k+1 on one opposing terminal, 1 on each other opposing terminal, and zero elsewhere. The unrestricted share is 2k, and direct enumeration verifies the connected share is 2k−1. As usual, the one-valuation ratio gives the two-agent guarantee by cut and choose, and identical valuations show sharpness.

## Replay

```
sha256sum -c SHA256SUMS
node verify.cjs
```

The standalone verifier checks 17+25 graph types, their labeled coverage, 34 exact lower witnesses, and 72 disconnected roots through 14,746 tree nodes and 7,409 exact leaves. No numerical solver is needed. For optional regeneration in a separate copy, run `FREEZE=1 node extended.cjs n M T`, where `(n,M,T)` is `(6,6,5)`, `(7,8,7)` or `(7,6,5)`. The generator tries extra types and may report a valid threshold failure where that requested connected share is too high. The archived verifier reads only the eight designated certificate files. No Lean or results outside the specified complement family are claimed.
