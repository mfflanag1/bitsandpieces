# OP-68 follow-up: exact eight-vertex price 10/9

**Result.** Every simple eight-vertex graph that is (2,4)-linked but not (2,5)-linked has two-agent price of connectivity exactly 10/9, for arbitrary nonnegative real additive valuations. In addition, the 1,024 labeled spanning supergraphs of the AFTD OP-68 graph are classified: the original alone costs 15/13; 518 cost 8/7, 453 cost 10/9, 51 cost 12/11, and the complete graph alone costs 1. The graph classification lemma below applies to all n >= 8, but the new numerical upper bound does not. This is a certificate proof, not a Lean formalization.

## Definitions and attribution

For one additive valuation v, the unrestricted two-way maximin share is the maximum over partitions of the smaller part value. The graph-constrained share restricts both parts to connected induced subgraphs. The price is the smallest universal ratio of unrestricted to graph-constrained shares. This per-valuation statement also gives the two-agent allocation guarantee: one agent cuts at their graph-constrained guarantee, and the other takes their preferred bundle, worth at least their ordinary maximin share. Equal valuations give the sharpness implication back.

A graph is (2,k)-linked if each disjoint pair of terminal sets of sizes 2 and k can be put on opposite sides of a connected partition. This is equivalent to the two disjoint connected supersets definition for a connected graph: repeatedly add an unassigned vertex adjacent to one of the connected subsets. All graphs covered by the theorem are connected.

Sources: [Bei, Igarashi, Lu and Suksompong, The Price of Connectivity in Fair Division, v3](https://arxiv.org/pdf/1908.05433#page=11), especially Proposition 3.9 (lower bounds) and Theorem 3.11 (matching complements); [AFTD OP-68](https://rainwangphy.github.io/aftd-platform/blog/2026-10-06-op-68/); [the exact OP-68 base result](https://github.com/mfflanag1/bitsandpieces/pull/1) for the base 15/13, supplemented by the separate one-edge-neighborhood package for the 8/7 upper certificates. The present 10/9 theorem is independent of the base and one-edge certificates.

## Structural reduction

Let F be the complement. If F has a vertex with at least three neighbors, take that vertex and one neighbor as the size-two terminal set, leave two other neighbors unused, and put all remaining vertices in the opposite terminal set. The vertex cannot be connected to its partner. If F has maximum degree at most two but contains a 4-cycle, the corresponding four vertices induce two disjoint edges in the original graph; take the pair across these edges, and put the opposing terminals outside the cycle. Conversely, if F has maximum degree at most two and no 4-cycle, every induced original subgraph on at least four vertices is connected: a disconnected split has either a vertex missing at least three cross-edges or a 2-by-2 complete cross-nonedge pattern. Place the two spare vertices with the pair and use the other n-4 vertices unchanged. Thus for n >= 8, (2,n-4)-linked is equivalent to this complement condition. Likewise, (2,n-3)-linked is equivalent to a matching complement: if F has a degree-two vertex, its second neighbor can be the one spare and cannot bridge the pair in the original graph; for a matching complement any third vertex bridges any nonadjacent pair, and the other side is connected. With no spare vertices, (2,n-2)-linked is equivalent to completeness within this class.

An inclusion-maximal allowed complement is a union of cycles of lengths other than four and at most one path, counting an isolated vertex as a one-vertex path. Two paths could otherwise be joined, and a path with at least three vertices could be closed except when it has four. On eight vertices the list is exactly C8, C7 + isolated vertex, C6 + edge, C5 + C3, or C3 + C3 + edge. A four-vertex path cannot coexist with cycles on the remaining four vertices. Adding original edges never increases the price; it therefore suffices to bound these five representatives.

## Exact upper certificates

Take an ordinary maximin cut with smaller-side value M > 0. Scale by 10/M, then decrease coordinates on the larger side proportionally until both sides have value 10. Any connected cut whose two side values are at least 9 in this decreased valuation proves the original guarantee. When M = 0 the guarantee is immediate. If the ordinary cut is connected it needs no proof; otherwise its normalized side weights are the root constraints.

Assume every connected cut has some side with value strictly less than 9. At each branch the binary tree records the decision for both possibilities, so it covers all failures. Each leaf stores positive integer coefficients for a selection of sides assumed strictly low along its path. Let Z be their sum and c(i) their total incidence weight on vertex i. Every leaf verifies 10(c(i)+c(j)) >= 9Z for every i,j on opposite sides of the root. Consequently 10 min_left c + 10 min_right c >= 9Z. Nonnegativity and the two sums of 10 say the weighted sum of low side values is at least 9Z, contradicting the strict lows. Integer replay verifies connected branches, all disconnected roots, positive coefficients, and the cross inequalities. The proof applies to reals; the generator's floating point is not trusted.

For the reverse bound, failure of (2,5)-linkedness gives 10/9 by Proposition 3.9, with an explicit integer witness constructible from any failed terminal pair. These exact bounds agree.

## Spanning-supergraph corollary

The ten possible additions give 1,024 labeled graphs. A direct scan finds 519 first failures at k=4 (including the original), 453 at k=5, 51 at k=6, and the complete graph. For the 518 strict supergraphs in the first group, each contains a one-edge extension with certified upper 8/7 and Proposition 3.9 gives the matching lower bound. The k=5 group uses the new theorem; the k=6 group uses the original matching-complement theorem. The base uses the separately established exact 15/13 proof. Combining these separately certified pieces is what gives the entire table.

## Replay

From this directory:

    sha256sum -c SHA256SUMS
    python3 verify.py

The offline Python replay uses the five frozen certificates and independent connectivity by component merging. It additionally enumerates all 8,032 labeled maximal allowed complements and checks that the five orbits cover exactly those. It checks 66 disconnected roots, 66,232 nodes and 33,149 exact contradiction leaves (29,014 tight). No external solver, package or floating point is needed for this proof replay. Run without Python's -O flag.

Optional certificate regeneration and all-supergraph lower witness check:

    cat generator.js replay.js > replay-suite.js
    node replay-suite.js

Node separately checks the leaves with BigInt and replays all 1,024 labeled supergraphs and 1,022 sharp integer valuations for the strict noncomplete supergraphs. Retained outputs are provided. The first next question is whether the upper bound (2n-6)/(2n-7) holds for the same complement class beyond eight vertices.
