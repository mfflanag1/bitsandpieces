# Exact price of connectivity for the entire (2,n−4) tier

**Theorem.** For every n ≥ 8, every simple n-vertex graph G that is (2,n−4)-linked but not (2,n−3)-linked has two-agent price of connectivity exactly **(2n−6)/(2n−7)** for arbitrary nonnegative real additive valuations. In particular the complement may be a single long cycle or path. This is a hand proof, not a finite certificate or a Lean formalization.

This proves this tier of [Bei, Igarashi, Lu and Suksompong, Conjecture 3.10](https://arxiv.org/pdf/1908.05433#page=11). Their Proposition 3.9 already gives the lower bound. The more general conjecture does not follow from this theorem.

## 1. Graph and valuation reductions

Let F be the complement. The graph is (2,n−4)-linked exactly when F has maximum degree at most two and no 4-cycle. If a vertex v has three missing neighbors, require it with one of them; leave the other two free and put everyone else on the opposite side. It cannot connect to its partner. If the maximum degree is two and F has a 4-cycle, require a pair across the two G-edges induced by the cycle and put all outsiders on the other side. Conversely, under the two complement restrictions every induced G-subgraph of size at least four is connected: a disconnected split forces either a complement degree of at least three or a complement 4-cycle. Put both free vertices with the pair and keep the opposing side of size n−4. The same argument with one free vertex shows that (2,n−3)-linked is equivalent to F being a matching: if v has two missing neighbors, take one as partner and the other as the free vertex; for a matching complement every outsider bridges a nonadjacent pair.

Write k=n−3. For a single valuation, fix an ordinary maximin cut. If its smaller value M is positive, reduce weights on the larger side proportionally until both sides have value M, then scale so both sides have value 2k. It suffices to find a connected cut with both values at least 2k−1 for the reduced weights. If M=0 the guarantee holds because a connected graph has a connected bipartition. If the original cut is already connected it works. Otherwise exactly one side S is disconnected, with two or three vertices; call the other side U. Both have total weight 2k. Throughout, a cut with either side within 1 of 2k has both sides within 1 of 2k.

The single-valuation bound gives the two-agent result by cut and choose: the cutter uses a connected maximin cut, and the other agent's favorite side is worth at least their ordinary maximin share. Identical valuations give the converse for the sharp example.

## 2. Subset-sum tools

For a finite set of real numbers with successive gaps at most 2, adding a shifted copy with shift a preserves the gap bound if a ≤ 2 plus the span of the old set. Indeed within each copy the gap bound holds, and the separating gap, if any, is at most 2.

If q positive weights each exceed 1 and total at most 2q, their subset sums, including both endpoints, have gaps at most 2. In increasing order, the jth weight is at most (2q−j+1)/(q−j+1) ≤ j+1, by (j−1)(q−j) ≥ 0. The preceding sum is at least j−1, so induct on the shifted-copy observation starting from {0}.

When q=k and the total is at most 2k, a nonempty proper subset can approximate any t in [1,k] within 1. Removing endpoints leaves the gap bound; the least retained sum is at most 2 and the largest is at least k−1. We use this restriction only when both sides need an outside vertex.

## 3. A disconnected three-vertex side

The subgraph G[S] is either one edge and an isolated center, or three independent vertices. In the first case the center misses exactly the two leaves and so is adjacent to all outsiders. Each outsider also sees at least one leaf, since missing both would make a 4-cycle in F with the center. In the second case the complement induces a triangle on S, so each outsider is adjacent to all three vertices. Thus any outsider bridges S; if one weighs at most 1, add it to S and both sides are connected (the other side retains at least four vertices).

Otherwise all k outsiders weigh more than 1 and total 2k. For the center-and-edge case, split S into its two connected components. Let the one of lower value have weight t≤k. If t≤1, simply remove it. Otherwise exchange it for an outside subset of weight within 1 of t; all outside vertices link to both components, so both new bundles are connected. Each bundle now contains one of the components, whether or not it also contains outsiders.

In the triangle-complement case, either S has a singleton of weight at least 2k−1, or there is a nonempty proper subset D of S of weight t in [1,k]. To see this, use any item already in [1,k]; if all are below 1, accumulate until reaching 1; and if one exceeds k, the remainder has weight below k and is either an admissible D or has weight below 1. The heavy singleton works because its complement is connected. Otherwise exchange D for a nonempty proper subset of outsiders of weight within 1 of t. Both sides contain an original S vertex and a common outsider, hence are connected.

## 4. A disconnected two-vertex side

Let S={v,x}, so vx is a complement edge. Let R be the outsiders adjacent in G to both endpoints. There are zero, one or two other outsiders (exceptions). Any member of R weighing at most 1 can be added to S, so assume all R weights exceed 1. Write C for their total.

**No exception.** Split v and x and fill the v side with a subset of R within 1 of w(x). Here |R|=k+1, C=2k and each R vertex connects to both endpoints. The subset-sum gap bound applies.

**One exception, missing both endpoints.** Its two complement neighbors are exhausted, so it sees all R vertices. Now |R|=k. Split the endpoints, keep the heavier with a nonempty proper subset of R of weight within 1 of the lighter endpoint's weight, and put the exception on the other side with the rest of R. If the lighter endpoint weighs at most 1, use the heavier singleton instead and take its connected complement. Otherwise the proper-subset lemma applies, and the exception is connected through R.

**One exception, missing just one endpoint.** Name it e; it sees v and misses x. First try putting e with v. To fill the x side the target from R is w(v). Since |R|=k, C≤2k and the subset-sum gaps are at most 2, this works whenever w(v)≤C+1, including the endpoints. If w(v)>C+1, then w(x)<k−1 because C>k, and w(e)>1 because C=2k−w(e). Put e with x instead. The target from R for the x-and-e side is u=C−w(x). Choose any b in R adjacent to e; such a b exists because e has at most one complement neighbor outside S. Then C−w(b)>k−1>w(x), so w(b)<u. The other k−1 R weights total C−w(b)<2(k−1), as w(e),w(b)>1. Their subset-sum gaps are at most 2 and u−w(b) is within their range. Use b and an appropriate subset of the others for x and e, connecting them through b. The remaining vertices of R all connect to v.

**Two exceptions.** Name them e and f so e misses x and sees v, while f misses v and sees x. The exceptions see each other, since the contrary would create the complement 4-cycle v,x,e,f. If their total q is at most 1, add both to S: the resulting path v,e,f,x is connected and so is the other side. Otherwise |R|=k−1 and C=2k−q<2|R|+1. In a cut separating v and x, the v side can take neither exception, just e, or both. All three choices connect the exceptions to the respective endpoint even with no R vertices; every R vertex is free to go on either side. The possible added weights on the v side therefore include the R subset sums shifted by 0, w(e), or q.

If both exception weights are at most 2, the initial set {0,w(e),q} has gaps at most 2 and span q>1. Put p=|R| and sort its weights. Since C≤2p+1 and all weights exceed 1, the jth weight is at most (2p−j+2)/(p−j+1) ≤ j+2, using the previous inequality and 1/(p−j+1)≤1. When introducing this weight, the old span is q plus the preceding sum, hence is at least j. Thus the shifted-copy argument preserves gaps at most 2. The final range is [0,2k], covering w(x) within 1.

If one exception weighs more than 2, then C<2p. The R subset sums alone have gaps at most 2. By relabeling endpoints, target the lighter endpoint weight t≤k from these unshifted sums. Since C>p=k−1≥t−1, the available range covers t within 1. Put both exceptions on the other side. Connectivity follows from the same endpoint construction.

This exhausts all disconnected cuts and proves the upper bound for every graph in the stated tier.

## 5. Sharpness and scope

Failure of (2,n−3)-linked supplies the lower bound by Proposition 3.9. An explicit matching witness: take a complement degree-two vertex v with neighbors x,y, give v and x each weight k, y zero, one opposing vertex weight k+1, the remaining k−1 opponents weight 1. The ordinary share is 2k. In an exact equal split v and x must be together, and their side can contain only y in addition. It is disconnected in G, so by integrality the connected share is at most 2k−1. The proof above supplies equality.

This supersedes the exact eight- and nine-vertex certificate results and the earlier small-component hand bound in this tier only. It does not address lower linkedness tiers or claim exhaustive literature priority.

## Replay

Run `node replay.cjs`. The verifier independently enumerates connected cuts for its labelled graph fixtures and checks their exact integer valuations; tests are not used in the proof.
