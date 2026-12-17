# Exact two-agent utilitarian price of connectivity for dense graphs

**Statement.** Let G be a finite simple graph on n vertices, with complement F of maximum degree at most two. Suppose n≥10, or n≥8 and F has no C4. With two agents whose nonnegative real additive valuations each sum to one, the supremum of optimal unconstrained total welfare divided by optimal connected total welfare is exactly:

| Complement F | Price |
|---|---:|
| Empty | 1 |
| Nonempty matching | 2(n−2)/(2(n−2)−1) |
| Maximum degree two, no C4 | 2(n−3)/(2(n−3)−1) |
| Contains a C4 | 2(n−4)/(2(n−4)−1) |

Both bundles may be required to be nonempty without changing this result. This is the **utilitarian** price, not the connected maximin-share ratio in OP-68. [Bei, Lam, Lu and Suksompong, arXiv:2405.03467v2, §4](https://arxiv.org/html/2405.03467v2#S4) give the normalized model and already proved the matching row (Theorem 4.1). The degree-two rows are the extension proved here. The proof is not a finite extrapolation.

## Upper bound

A disconnected induced subgraph of G has at most four vertices: for any component, every vertex in it is adjacent in F to every vertex in the other components, so both this component and its remainder have size at most two. If there are four vertices, the split must be 2+2 and F on the four vertices is a C4. In the C4-free regime every induced subgraph on four or more vertices is connected.

Write d(v)=u1(v)−u2(v), let A be the set assigned to agent 1 by a welfare-maximizing unconstrained allocation, and B its complement. Choose the itemwise maximum, breaking ties arbitrarily. Then d≥0 on A and d≤0 on B, and the optimum is 1+D where D=sum(A,d)=sum(B,−d) lies in [0,1]. If D=0 any connected bipartition gives welfare 1 (a singleton and its complement suffice). If D>0 both sides are nonempty. If this allocation is disconnected, relabel agents so A is the disconnected side. Both sides cannot be disconnected by the size bounds. It suffices to find k pairwise disjoint subsets R of B such that moving any one R to A connects both sides, where k=n−2,n−3,n−4 in the three nontrivial rows. One move then loses at most D/k, giving ratio at most (1+D)/(1+D−D/k) ≤2k/(2k−1).

- If F is a matching, A is a missing pair and all n−2 singleton moves work.
- If |A|=2, its two vertices are F-adjacent. At most two vertices of B lack adjacency to at least one of them in G (call these blockers). Every other singleton works. If F has no C4 and there are exactly two blockers, they are distinct outer F-neighbors, one for each endpoint, and cannot be adjacent in F, since that would close a C4. Moving both supplies a G-path through the blockers and gives an additional disjoint repair. This yields the claimed k in both regimes.
- If |A|=3, either all its pairs are edges in F, or F[A] is a two-edge path. In the first case all A vertices have exhausted their F-degree; any B singleton works. In the second case the middle vertex has exhausted its degree, and the endpoints form an edge of G. A B singleton works unless it is F-adjacent to both endpoints. There is at most one such vertex, and it would close a C4 with the middle vertex, so there are at least k singleton moves in both regimes.
- If |A|=4 it is a C4 component of F, so all n−4 singleton moves work.

In every case where at most one vertex is moved, the remaining B has size at least five if n≥10 (in the C4-free regime, at least four). The only move of two vertices is for a missing pair in a C4-free complement, so the remaining B has size at least four. Thus the claimed repairs do connect both sides.

## Sharp witnesses

Choose an F edge uv. Agent 1 assigns half her value to each of u,v and zero elsewhere. Let B=V∖{u,v}, and call its common G-neighbors of u,v the bridges. Agent 2 has value zero on u,v. The unconstrained optimum is 2. Any connected allocation giving agent 1 at most one of u,v has total welfare ≤3/2. A connected allocation giving her both must pay for a path joining them.

- Matching: spread agent 2's unit value equally across the n−2 bridges. A path must use a bridge.
- Maximum degree two, no C4: choose an edge incident to a degree-two vertex. If there is one blocker, spread the value equally across the n−3 bridges; the sole blocker is not a path by itself. If there are two blockers, use 1/(n−3) on each bridge and 1/(2(n−3)) on each blocker. (There are n−4 bridges.) A path needs a bridge or both blockers, and either costs at least 1/(n−3).
- C4: choose uv in that cycle. Spread value equally across the n−4 bridges and give zero to the two blockers. The two blockers do not form an edge in G, and each connects to at most one of u,v. A path therefore must use a bridge.

Since k≥2, both cases give total welfare at most 2−1/k, which matches the upper bound. All valuations in the witnesses are rational.

## Replay and limits

Run `node replay.cjs`. It generates every disjoint-path-and-cycle complement type at n=8,…,12 (with the C4 cases included for n≥10), enumerates every nontrivial bipartition of each resulting G, verifies the disjoint repair counts directly from connected cuts, and computes the exact connected optimum of the explicit rational witness using integer weights. The proof above covers all orders in the statement; the replay checks instances, not the universal quantifier. The theorem does not cover denser complements of maximum degree three or more. The small C4 cases n<10 are not claimed.
