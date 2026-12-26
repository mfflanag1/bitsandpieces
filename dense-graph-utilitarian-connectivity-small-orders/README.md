# Exact utilitarian connectivity prices at orders 3–9

This is a finite supplement to the dense-graph utilitarian price proof. For **every connected simple graph with three through nine vertices and complement maximum degree at most two**, it certifies the exact two-agent utilitarian price of connectivity for nonnegative additive valuations each normalized to total one. Components of the complement may include four-cycles.

Together with the hand theorem at n≥10, this completes the classification for the degree-two complement family. The connected two-vertex graph is complete and has price one. This is the welfare objective of [Bei, Lam, Lu and Suksompong](https://arxiv.org/html/2405.03467v2#S4), not the maximin-share objective of OP-68. Their Theorem 4.1 already covers the matching complements, and their cycle/tree theorems cover some other small entries.

## Four-cycle boundary

Here Pk and Ck denote a path and cycle on k vertices in the complement. At eight vertices with a four-cycle in the complement:
- 8/7 for C4 plus a matching on the other four vertices (including the empty matching);
- 32/27 for C4 plus P3+P1 or C3+P1;
- 16/13 for C4+P4;
- 4/3 for C4+C4.

At nine vertices, the price is 10/9 for every complement containing C4 except C4+C4+P1, where the price is 8/7.

There is also a short hand proof for nine vertices. In the sign-optimal welfare partition, a disconnected side A has at most four vertices. If A has size 2 or 3, the singleton bridge counts of the dense-graph theorem give at least five repairs and leave a connected rival side of at least five vertices. If A has size four, it is a C4 component in the complement. All five opposing vertices are bridges. The sole way removal of such a vertex disconnects the rival side is if its other four vertices form a second C4 component. Thus the exceptional graph has four singleton repairs and the others have five. The standard pair in a C4 is the 10/9 witness for ordinary graphs. For the exceptional graph, put each agent's value uniformly on one of the two C4 components, giving the isolated complement vertex zero value. Keeping all eight positive items with their original owners disconnects one side regardless of where the remaining item goes; changing any positive assignment loses at least 1/4. This attains 8/7.

## Exact reduction and certificates

Let d(v)=u1(v)−u2(v) and A be the set assigned to agent 1 in the itemwise welfare optimum, with ties broken arbitrarily. Write B=V∖A. Then D=sum(A,d)=sum(B,−d) is in [0,1] and the optimum is 1+D. For D=0 there is no welfare loss. Otherwise A and B are nonempty. Divide the absolute differences by D to obtain nonnegative weights w summing to one on each side. For a connected bipartition with first bundle S, define its loss at these weights to be w(A symmetric-difference S). Actual welfare is 1+D minus D times that loss.

For each disconnected root A|B and each graph the data give:
1. A rational weight vector w with the two unit sums, whose minimum loss among connected partitions is exactly L. Giving each agent those weights on its own side and zero on the other gives normalized utilities, D=1, and the ratio 2/(2−L).
2. A rational convex combination of connected bipartitions. Its probability of changing any vertex is bounded by c_A or c_B on the appropriate root side, with c_A+c_B=L. For every admissible weight vector, the expected loss of this mixture is at most L, so some connected bipartition has loss at most L. The ratio (1+D)/(1+D−DL) is maximized at D=1. No computation over real inputs is needed.

Interchanging the two sides covers the reverse orientation and connected roots cost zero. If empty bundles are allowed as well, their welfare is exactly one; a connected nonempty bipartition can always reach at least one by choosing its better orientation, so the result is unchanged.

## Replay

```sh
sha256sum -c SHA256SUMS
python3 verify.py
```

The verifier requires only the Python standard library. The independently written verifier enumerates complement types by a component multiset: every graph of maximum degree two is uniquely a disjoint union of paths and cycles. It recomputes induced connectivity, checks coverage of every disconnected cut up to reversing sides, then checks both sides of each rational certificate directly. Numerically proposed duals are not trusted. The emitted table lists all exact prices with counts. Coverage: 183 connected types, 3 excluded disconnected types, 1,455 disconnected roots, 458,976 exact witness-versus-cut comparisons, and 7,298 checked terms in the upper mixtures. No claim is made for complements with degree at least three.
