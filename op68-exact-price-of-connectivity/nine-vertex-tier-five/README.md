# Exact two-agent connectivity price 12/11 on the nine-vertex tier

Every simple nine-vertex graph that is (2,5)-linked but not (2,6)-linked has two-agent price of connectivity exactly **12/11** for arbitrary nonnegative real additive valuations. This extends [the eight-vertex result](https://github.com/mfflanag1/bitsandpieces/pull/2), not the lower linkedness tiers. Larger graphs are not covered. The upper bound is a finite, exact certificate proof, not a Lean formalization.

## Definitions and sources

For one additive valuation, compare the greatest possible smaller-side value of a bipartition (ordinary maximin share) with that of a bipartition whose two sides induce connected subgraphs. The price is the least uniform multiplicative loss. This yields a two-agent guarantee by cut and choose, with the cutting agent using a connected maximin cut, the choosing agent's favorite side worth at least their ordinary maximin share. Identical valuations give the reverse implication for worst cases. For background and the standard lower bound see [Bei, Igarashi, Lu and Suksompong, v3, Proposition 3.9](https://arxiv.org/pdf/1908.05433#page=11). The earlier [AFTD OP-68 counterexample](https://rainwangphy.github.io/aftd-platform/blog/2026-10-06-op-68/) lives in a different tier.

A graph is (2,k)-linked when any disjoint terminal sets of sizes 2 and k can be included in two disjoint connected vertex sets. In a connected graph these sets can be extended to a connected bipartition: add an unused vertex adjacent to either set until all are used.

## Structural reduction for all n ≥ 8

Write F for the complement. The following holds:
* (2,n−4)-linked iff F has maximum degree at most two and no 4-cycle.
* (2,n−3)-linked iff F is a matching, possibly empty.

If F has a degree-three-or-more vertex v, require v and one missing neighbor together, leave two other missing neighbors as the only spare vertices, and require everyone else in the opposite set. The small side cannot connect v to its partner. If F has maximum degree two and contains a 4-cycle, the four vertices are two disjoint edges in the original graph. Require a pair across the edges and put all outside vertices in the other terminal set. Conversely, any original subgraph induced on at least four vertices is connected under the stated conditions, since a disconnected split forces either at least three missing incident edges at one vertex or a missing 4-cycle. Put both spare vertices with the pair. For the second characterization, a degree-two complement vertex has two missing neighbors: make one its partner and leave only the other as spare. Conversely, one spare connects any pair in a matching complement, and the other side is connected.

An inclusion-maximal F subject to the first condition consists of cycles other than C4 and at most one path, where a singleton counts as a path. Two paths could be joined at their endpoints; a path of order ≥3 can be closed unless its order is four. Thus the possible path orders are 0 (absent), 1, 2 and 4. The cycle partitions of the leftover vertices give exactly the seven nine-vertex types C9, C6+C3, 3C3, C8+P1, C5+C3+P1, C7+P2 and C5+P4. Every graph in the tier contains the complement of one of these as a spanning subgraph. Adding original edges only improves the connected share.

## Exact upper and lower proofs

Given an ordinary optimal cut whose smaller side has weight M>0, scale by 12/M. Decrease the larger-side weights proportionally to make each side have weight 12. It suffices to find a connected cut with both weights at least 11 in this smaller valuation. If the ordinary cut is connected we are done; if M=0 the guarantee is immediate. Otherwise the normalized cut is a disconnected root. The verifier proves that the supplied root orbits cover all the disconnected cuts up to graph automorphisms and exchanging sides.

Suppose no connected cut has both sides of weight at least 11. At each binary branch, one of the two connected sides is strictly below 11, so all failure possibilities reach a leaf. A leaf supplies positive integer multipliers on previously assumed-low sides. Let Z be their sum and c(v) the sum incident to v. The checker verifies 12 times the sum of the two root-side minima of c is at least 11Z. Since each root side has total weight 12 and weights are nonnegative, the weighted sum of low-side values is at least 11Z. But all these sides are strictly below 11, a contradiction. No numerical optimizer is needed to check this proof.

For sharpness, pick a complement degree-two vertex v (it exists by failure of (2,6)-linkedness), with complement neighbors x,y. Give v and x value 6 each, y value zero, one of the other six vertices value 7, and the other five value 1. An ordinary split has smaller-side value 12. A 12-versus-12 split must put v and x together, since neither can supplement its 6 with exactly 6 from the remaining labels. Their side is then a subset of {v,x,y} and cannot connect v. Thus the connected share is at most 11 by integrality, matching the upper guarantee.

Together with [Theorem 3.11 of Bei et al.](https://arxiv.org/pdf/1908.05433#page=11), this classifies all nine-vertex (2,5)-linked graphs: 12/11 in this tier, 14/13 for a nonempty matching complement, and 1 for the complete graph. No claim of exhaustive literature priority is made.

## Reproduction

In this directory, run:

    sha256sum -c SHA256SUMS
    node verify.cjs

The frozen certificate chunks and verifier need Node only. The verifier reconstructs exact graph connectivity, independently enumerates adjacency-preserving permutations, checks all 106 disconnected roots via 22 representatives, verifies 58,418 nodes and 29,220 integer contradiction leaves (26,773 tight), and checks seven explicit lower witnesses by enumerating cuts. The optimizer never runs in this replay.

To independently regenerate and replay the trees with the original implementation, run `node generate-and-check.js 9`. Its floating-point search proposes proof trees and weights, but the replay checks integer inequalities and never relies on floating-point validity. Tree shapes can depend on generator behavior; what matters for correctness is exact verification and complete root coverage.
