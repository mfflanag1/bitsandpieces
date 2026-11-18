# Independent chamber derivation

I derived this argument from the EFX definition and the brief, without reading the other chamber implementation or proof. The parameters are fixed agent count n≥2, chore count m, cheap-set pattern, and positive common costs 1 and r with r>2.

## Universal coefficient bound

For a fixed allocation X, observer i, rival j and own chore e, write S = X_i ∖ {e} and T = X_j. The signed cost difference is A + Br, where A counts cheap chores of S minus those of T, and B counts expensive chores of S minus those of T. Disjointness gives |A|+|B| ≤ |S|+|T| ≤ m−1. An isolated zero in r>2 has reduced form p/q with p,q positive and p+q ≤ m−1. Counting coprime p>2q under this bound, then adding one for the interval beyond the last fraction, gives 11 open chambers for m=11 and 24 for m=16. Identically zero rows impose no breakpoint.

## Tighter bound on where EFX can change

Each allocation's feasible ratios form the intersection of finitely many closed affine half-lines, hence a closed interval (possibly a point or empty) relative to r>2. At an interior boundary r₀ of a nonempty feasible set at least one tight comparison has a nonzero slope. Otherwise all nonconstant comparisons are locally strict and feasibility extends to a neighborhood. At that tight comparison, write r₀=p/q in lowest terms. Then (|A|,|B|)=(kp,kq) for an integer k≥1, with opposite coefficient signs. In particular the disjoint S and T together contain at least k(p+q) items. One contains at least kq expensive items, so their common cost at the boundary is at least kp.

For each of the other n−2 bundles U, EFX of X at the boundary includes c_i(S) ≤ c_i(U) for the same e. Since each item costs at most p/q, every U contains at least kq items. Adding back e gives

    m ≥ 1 + k(p+q) + (n−2)kq ≥ 1 + p + (n−1)q.

This bounds the changes of the entire EFX status of each allocation. A single comparison in an allocation that is already infeasible can switch at other ratios. For n=5, m=11 the only candidate interior boundaries are 3,4,5,6, giving five open chambers. For n=5, m=16 they are 5/2, 3, 7/2 and the integers from 4 through 11, giving twelve chambers.

## Sharpness for a fixed allocation

For any coprime p>2q and n≥2, take m₀ = 1+p+(n−1)q. Give observer i a bundle of p+1 cheap chores, and every other agent a bundle of q chores expensive to i. Make each chore cheap for its recipient and expensive for every other observer. One row then imposes p≤qr. Every other row is EFX throughout r>2, as its own trimmed cost is q−1 and each rival bundle costs at least qr. This produces a fixed allocation whose EFX interval is exactly [p/q,∞) inside the permitted domain.

For any n≥3 and m≥m₀, designate one rival to keep a bundle of q chores for comparison with i. Write m−m₀=tn+s with 0≤s<n. Give the s extra chores round-robin to the other n−2 agents, with cost 1 for the recipient and r for all other agents. Each receives at most two because s≤n−1≤2(n−2). For those agents the largest trimmed cost is now q+1, and every rival bundle still costs at least qr, where qr>2q≥q+1. Agent i still compares against the designated rival's q expensive chores. Last, add t rounds of universally cheap chores, one to each agent in each round. Each owner already has a cheap chore. Every largest trimmed cost and every comparison bundle cost rises by exactly t, preserving every agent's EFX status. Consequently all listed candidate boundaries can occur for the menu of allocations at every admissible m (n≥3). A different allocation may remain feasible across the same boundary, so this construction makes no lower-bound claim on the number of chambers needed for an existence-only decision.

## Endpoints and coverage

The set of EFX-feasible ratios for a whole instance is a finite union of closed sets relative to r>2. The entire EFX menu is constant on each open interval between the candidate boundaries. A no-EFX ratio would belong to an open interval of no-EFX ratios and hence some open chamber would contain a no-EFX sample. Thus existence at one point per open chamber implies existence at all ratios, including the internal boundaries. When both adjacent chambers have no EFX allocation a boundary may still support one, so an exact report of existence *at* such a boundary requires evaluation there.

## Check

The independent checker constructs every admissible example for 3≤n≤7 and 1≤m≤18. It evaluates all owned-item deletions against every rival at r₀ and at one ratio strictly on each side. Each of 406 witnesses returned false, true, true, for 1,218 exact EFX decisions. [Checker](chambers_review_witnesses.py) · [transcript](chambers_review_witnesses.log)
