# Exact two-agent price of connectivity of the OP-68 graph

**Theorem.** For the eight-vertex graph `poc8_graph`, the price of connectivity is exactly **15/13**. With the reciprocal convention this is the guarantee **13/15**. This covers every nonnegative real additive valuation on this one graph, not just rational or bounded integer weights.

## Prior work and scope

Bei, Igarashi, Lu and Suksompong introduced this question in [The Price of Connectivity in Fair Division](https://arxiv.org/abs/1908.05433). The [AFTD OP-68 report, October 6, 2026](https://rainwangphy.github.io/aftd-platform/blog/2026-10-06-op-68/) supplied the graph and a valuation witnessing a ratio of at least 15/13, refuting the linkedness prediction 8/7 on that graph. Its discussion explicitly asks whether 15/13 is the exact worst case. The new part here is the matching upper bound. This is an exact certificate proof, not a Lean formalization. It does not characterize other graphs or settle the intermediate k=3 case of the linkedness conjecture.

The graph has vertices 0 through 7 and edges
`04 05 06 07 13 15 16 17 23 24 26 27 36 37 45 47 57 67`.

## Proof

For nonnegative weights w, let M(w) be the maximum of the smaller side's weight over all bipartitions, and C(w) the same maximum over bipartitions in which both nonempty sides induce connected graphs. The ratio is M(w)/C(w), when C(w)>0.

**Lower bound (AFTD's witness).** For w=(5,5,5,1,1,1,12,0), the split {0,1,2} versus the rest is 15:15. The total is 30, so M=15. The exact check of the 91 unordered connected bipartitions gives C=13. This is the prior witness, not a new lower-bound construction.

**Normalization.** Suppose M(w)>0, and let A, A^c be a maximizing unrestricted split. Scale weights separately on its two sides so each side sums to 15: multiply the weight at i by 15/w(A) for i in A, and 15/w(A^c) otherwise. Call the resulting weights x. Then x is coordinatewise no larger than (15/M(w))w, because both original side sums are at least M(w). If x has a connected split of smaller side at least 13, the same split for w has smaller side at least (13/15)M(w). The zero-maximin case is immediate. Thus it is sufficient to prove the bound for the real slice x(A)=x(A^c)=15 for each nonempty proper A. If A is connected and its complement is connected, we already have a 15:15 split.

**Exhaustive branch proof.** There are 127 unordered nontrivial cuts, represented by the side containing vertex 0, of which 91 are connected on both sides and 36 are not. There is a complete binary proof tree for each of the 36 remaining root slices. Suppose there is no connected split with smaller side at least 13. For any connected cut, one of its two sides then has weight strictly less than 13. Each branch splits into both choices for this side. All leaves are contradictions, established by the following rational certificate.

A leaf specifies nonnegative rational coefficients z_j summing to one, supported on the chosen low sides S_j along its path. Write c_i = sum_{j:i in S_j} z_j. The checker verifies that min_{i in A} c_i + min_{i in A^c} c_i >= 13/15. Therefore

    13 > sum_j z_j x(S_j) = sum_i c_i x_i
       >= 15 (min_{i in A} c_i + min_{i in A^c} c_i) >= 13,

which is impossible. This argument is linear over the reals and uses strictness at the correct endpoint: equality 13 is allowed for a connected split. It does not use a valuation grid or the accuracy of any numerical solver.

## Replay

From the extracted directory:

```sh
sha256sum -c SHA256SUMS
python3 verify.py
node verify.mjs
```

The Python verifier uses standard-library fractions and recompiles the 91 cuts from the explicit graph. Its linkedness check covers all 560 disjoint terminal pairs of sizes 2 and 3. The negative (2,4) witness is {0,1} versus {2,5,6,7}. Checking connected partitions suffices for linkedness: any disjoint connected terminal sets in a connected graph can be grown by one adjacent unassigned vertex at a time to a full partition. The separate JavaScript checker uses BigInt, a different connectivity routine, an iterative traversal, and the equivalent test of every pair of vertices on opposite sides of the root cut. Both verify the prior witness. They check 36 trees, 24,484 nodes, and 12,260 leaves; max depth is 26. There are 550 leaf certificates exactly tight in the coverage inequality.

`generate.py` is optional. It uses SciPy/HiGHS as an untrusted proposer of rational leaf weights. Numerical outputs are not part of the proof: the supplied certificate passes both exact replays without SciPy.
