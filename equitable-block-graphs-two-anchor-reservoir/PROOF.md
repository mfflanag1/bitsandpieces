# A reservoir obstruction for equitable coloring of block graphs

## Exact results and published boundary

For a finite graph G let α(G,v) be the largest independent set containing v, let α_min(G)=min_v α(G,v), and let L(G)=max{ω(G), ceil((|V|+1)/(α_min(G)+1))}. The equitable chromatic number χ_=(G) is the least q for which the vertices partition into q independent classes of sizes floor(|V|/q) and ceil(|V|/q).

[Juho Lauri, arXiv:2608.14517v1](https://arxiv.org/html/2608.14517v1), Theorem 2, disproves the Dybizbański–Furmańczyk–Mkrtchyan additive gap-one conjecture. Its final paragraph asks whether a universal multiplier C with χ_=≤CL exists for all connected block graphs. That remains open here. We give an infinite family with ω=L=7 and χ_=10, and another family with χ_=/L→4/3 as L→∞, improving the latter asymptotic benchmark of 5/4 from Lauri's displayed family. The shared-reservoir idea generalizes Lauri's two-anchor/single-pendant obstruction, not a claim of its original discovery. The 10/7 ratio is not a record unrestricted lower bound: forests already require C≥3/2 (see at the end). Recent searches by article ID, author, multiplicative bound and equitable coloring did not locate an identical construction; no priority claim.

## Reservoir graph and lower bound

Let k≥3, l≥1, r≥1. Start with a central K_k, designate distinct vertices v,w,c, attach l private K_k blocks at v and l at w (each shares only its anchor), and attach r pendant leaves at c. This is a connected block graph with clique number k and
```
n=k+2l(k−1)+r,          α_min=min{l+r+1,2l+1}.
```
An independent set containing v uses at most one private vertex from each w-block, no others from the central clique or v-blocks, and at most all r leaves; the bound l+r+1 is attained. Similarly for w. The capacity for c is exactly 2l+1. Any other central vertex can use a private vertex from each attached clique. Any private clique vertex can be used together with c and one private vertex from each other block. A leaf can be used along with all other leaves and one private vertex per block, for 2l+r≥2l+1. These cover all vertex types.

The colors of adjacent v and w are distinct. If leaves are deleted, the class of either anchor has size at most l+1, so at least one such class has size at most D=l+1+floor(r/2) even when all leaves are available. In an equitable q-coloring this implies floor(n/q)≤D. Thus
```
χ_= ≥ max{k,1+floor(n/(D+1))}.                       (1)
```
Lauri's Lemma 6 is the one-shared-pendant analogue of this bound. The new point is quantitative sharing of any number of pendant leaves. For any fixed k,l,r and q≥k, the exact existence question in this family can also be represented by an integral feasible flow, not required in any of the analytic certificates below: preassign distinct central colors, have one private-block node of supply k−1 for each branch block, arcs of capacity 1 to its allowed colors except its own anchor, and one leaf supply node of value r with arcs to all colors except c's. Each color sends between floor(n/q) and ceil(n/q) total with its central occurrence already subtracted (clip the lower bound to zero if needed). All feasible assignments and integral flows correspond exactly. Because the actual problem has integer supplies and capacities, integral flow feasibility suffices.

## Infinite exact χ_=10 for L=7

Take k=7, l=60t, r=50t−1 for any integer t≥1. Then n=770t+6, α_min=110t, and L=7 since n+1=7(110t+1). The bound D=85t contradicts q≤9: floor((770t+6)/9)≥85t+1.

For an explicit equitable 10-coloring, color the central clique by 1,…,7 with v,w,c carrying 1,2,3. Give 25t−1 leaves color 1 and 25t leaves color 2. For the v-side private blocks prescribe total column counts by color
```
(0, 52t−1, 38t,38t,38t,38t,39t,39t+1,39t,39t),
```
and for the w-side
```
(52t,0,39t,39t,39t,39t,38t,38t,38t,38t).
```
Each side sums to 360t, each column is at most 60t, and each forbidden anchor color has zero copies. The following cyclic column-filling construction suffices, here and below. Given l row blocks, each with m₀ vertices, and nonnegative counts y_j≤l summing to lm₀, process colors consecutively, assigning each color j to its next y_j positions in one cyclic sweep of the l rows, with pointer retained between colors. No color uses a row twice; the full number of assignments is a multiple of l, so every row receives exactly m₀ colors. Apply with m₀=6. After adding central and leaf occurrences, colors 1,2,9,10 have size 77t and colors 3–8 have size 77t+1. This is equitable and verifies exact χ_=10.

## An asymptotically sharp family sandwich

Take r=l, k≥6 and l≥4. Then α_min=2l+1 and n≤k(2l+2)−1, so L=k. With D=l+1+floor(l/2), we prove
```
1+floor(n/(D+1)) ≤ χ_= ≤ ceil(n/D).                  (2)
```
The lower inequality is (1). Let q=ceil(n/D). Then q≥k, target class sizes ≤D, and all targets ≥l: since n≥11l+6, (D−l)≥l/2 and D≤7l/4, we have n/l−n/D = n(D−l)/(lD)>1, hence q≤n/l. Color the central clique by 1,…,k with anchors 1,2 and c color3. Give all l leaves colors 1 and 2. If target sizes of the anchor colors are A₁,A₂, each needs at least max(0,A_i−1−l) leaves to leave at most l for allocation to the opposite branch side. Each such minimum is ≤floor(l/2); respective maximum usable numbers A_i−1 have sum ≥2l−2≥l. Thus split the leaves to satisfy both, and let R₁,R₂∈[0,l] be the remaining needs of colors1,2. Assign each solely to the opposite side. All other colors have shared residual demands d_i in [0,D] after central coloring, total T=2l(k−1)−R₁−R₂≥2l(k−2).

For each shared color the number put on the v side may be any integer in [max(0,d_i−l), min(l,d_i)]. Since d_i≤D≤7l/4, the lower endpoint is at most 3d_i/7 and the upper at least 4d_i/7. The required v-side subtotal l(k−1)−R₂ differs from T/2 by at most l/2. As T/14≥l(k−2)/7≥l/2 for k≥6, this subtotal lies between the sum of the lower endpoints and the sum of the upper endpoints. Integer choices within intervals realize every intermediate integer sum (start at the lower endpoints and distribute the remaining units without exceeding upper endpoints). Use the cyclic column fill on each side to realize those counts in actual clique colors. This proves (2). Dividing through by k and letting k,l both tend to infinity gives χ_=/L→4/3, since n/(kl)→2 and D/l→3/2. The gap between the explicit lower and upper bounds in (2) need not be literally zero.

## Scope of the two-anchor lower method

When L=k, (1)'s two-anchor certificate cannot exceed ratio 10/7 in this reservoir model. For L=k the α(v) bound implies n+1≤k(l+r+2), so r≥[(k−2)/(k−1)]l−1. Put s=(k−2)/(k−1). Since floor(r/2)≥r/2−1/2,
```
n/(l+2+floor(r/2)) ≤ (k+2l(k−1)+r)/(l+1.5+r/2).
```
For fixed k,l this last expression decreases in r, by the sign of the derivative l+1.5−(k+2l(k−1))/2<0. Substitute r=sl−1 to get [k−1+(2(k−1)+s)l]/[1+(1+s/2)l], strictly below R(k)=2k(2k−3)/(3k−4) since R(k)>k−1. Thus the certificate is at most ceil R(k). For k=3,…,10 these ceilings are 4,5,7,8,10,11,12,14, and for k≥11, R(k)<4k/3 gives ceil R(k)/k<4/3+1/11<10/7. This limits **only the lower-bound method (1) with L=k** within this model; it is not a multiplicative upper bound for actual χ_= on this model or all block graphs.

## Forest comparison and replay

The tree u–b–v with two private leaves on u and two on v has seven vertices, ω=2, α_min=3 and L=2. Its unique bipartition sizes 2 and 5 rule out equitable two-coloring; the explicit coloring u=1,v=2,b=3 and the leaves on u colors 3,2 and those on v colors 1,3 is equitable. Thus C≥3/2 for arbitrary connected block graphs, consistent with the classical [Chen–Lih equitable tree theorem](https://www.sciencedirect.com/science/article/pii/S009589568471032X) and [Chang's short forest proof](https://arxiv.org/abs/math/0407235). The contribution of the new family is the exact fixed clique-number obstruction at k=7 and growing-clique asymptotic comparison, not a larger unrestricted constant.

`node replay.cjs` independently checks all clique adjacencies and color-class sizes for four exact 10/7 cases and 25 instances of (2), and exhaustively checks the small forest witness. The two universal constructions use no computational search.
