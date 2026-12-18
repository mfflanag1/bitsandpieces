# Exact utilitarian price of one missing edge, with any number of agents

## Statement

Let m ≥ 3 goods be the vertices of a complete graph except for one missing edge {u,v}. There are n ≥ 2 agents with nonnegative additive utilities, each normalized to total 1. Every good is assigned; empty bundles are allowed and every nonempty bundle must induce a connected subgraph. Write U for the unrestricted optimal sum of utilities and C for the connected optimum.

Set M = m−2, B = max(2,M), and L = max(2, ceil(M/(n−1))). Then

    max U/C = (B+L)/(B+L−1).

The maximum is attained. In particular, it is 4/3 for m=3 and (m−2+L)/(m−3+L) for m≥4. For eight goods it is 12/11 with two agents, 9/8 with three, and 8/7 with at least four. A second exact result is that, for any input valuation profile on this graph, one can compute a connected optimum with at most one transfer from any unrestricted optimum produced by assigning each good to a highest bidder.

## Proof: exact one-transfer loss

The only nonempty disconnected bundle is precisely {u,v}, so an unrestricted optimum is either already connected or has exactly one bad owner a. Write w(g)=max_i u_i(g). Choose an unrestricted optimum by assigning goods to highest-value agents; let a own exactly {u,v}. Every outside good has a winner different from a.

Define δ as the least of the following nonnegative losses:

- adding an outside good g to a: w(g)−u_a(g);
- moving an endpoint g ∈ {u,v} to any other agent i: u_a(g)−u_i(g).

Each move makes the entire allocation connected. Adding an outsider leaves a connected bundle for a and cannot turn another owner's bundle into {u,v}, since that owner has neither endpoint. Moving an endpoint leaves a singleton for a, and the recipient cannot own the other endpoint. Empty bundles are permitted.

Conversely, a connected allocation retaining both endpoints at a must give a an outside good, and a connected allocation not retaining both there changes the owner of at least one endpoint. Per-good losses from the unrestricted optimum are all nonnegative, so in either case its total loss is at least δ. Thus C=U−δ exactly. Finding the column maxima and the cheapest move takes O(nm) arithmetic/comparison operations.

## Proof: worst-case upper bound

Let A=u_a(u)+u_a(v), and let W be the sum of outside maxima, so U=A+W.

1. Every outside maximum is at least u_a(g)+δ. Summing gives W≥1−A+Mδ. Also, fix any agent i≠a. Both endpoint moves cost at least δ, so i's total on the endpoints is at most A−2δ. Hence i's outside total is at least 1−A+2δ and W is at least this total. Combining gives U≥1+Bδ.
2. A cheapest endpoint has value at most A/2≤1/2 to a; giving it away loses no more than its value, so δ≤1/2. Among the n−1 other agents, at least one wins at least ceil(M/(n−1)) outside goods. Each of those goods is worth at least δ to its winner, who has total value 1. Thus δ≤1/L.

Now δ/U≤δ/(1+Bδ)≤1/(B+L), which gives U/C≤(B+L)/(B+L−1). This proves the bound for every real-valued profile, not just a numerical grid.

## Proof: extremal profiles

For m=3, agent a values the two endpoints at 1/2 each, and everyone else values only the outside good at 1. Thus U=2 and δ=1/2.

For M≥2, agent a again values only the endpoints at 1/2 each. Give every other agent value 1/L on exactly L outside goods and zero elsewhere. Their L-element supports can cover all M outside goods, since L≤M and (n−1)L≥M: use successive cyclic blocks of L goods. Then every outside maximum is 1/L, and U=1+M/L. The least repair loses 1/L (adding an outsider), which is no greater than 1/2 (moving an endpoint). Therefore C=1+(M−1)/L and equality follows.

## Scope, prior work and replay

Bei, Lam, Lu and Suksompong, [Welfare Loss in Connected Resource Allocation, IJCAI 2024, Theorem 4.1](https://ijcai.org/proceedings/2024/0294.pdf#page=7), already compute the n=2 case on the larger family of complements of matchings. The [journal article, Discrete Applied Mathematics (2026)](https://www.sciencedirect.com/science/article/pii/S0166218X26000314) also treats arbitrary-agent paths, stars and cycles. The result here is the exact arbitrary-n formula on the narrower graph with exactly one missing edge, not a new two-agent result or a classification of larger matchings. With several disjoint missing edges, the upper-bound repair can create another bad bundle, so the same proof does not apply. Mandatory nonempty bundles or unnormalized utilities are not covered. No Lean formalization is claimed.

    python3 replay.py > actual.txt
    diff -u REPLAY.txt actual.txt

The verifier uses exact integer valuation profiles with a common denominator. It independently tests graph connectivity and exhaustively enumerates all owner assignments on five grids to check both optima and the formula's upper bound. It also checks the sharpness construction on 1,482 parameter pairs (m=3..40, n=2..40), with a second exhaustive allocation check for 15 of them (m=3..7, n=2..4). The finite replay supplements, but does not replace, the proof above.
