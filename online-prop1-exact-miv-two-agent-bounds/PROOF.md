# Two-sided bounds for deterministic two-agent online PROP1 with exact maxima

## Statement and source boundary

Consider two agents with additive nonnegative values for a stream of indivisible goods. Each item must be assigned immediately to one agent after revealing both of its values. Before the stream, announce that each agent's exact maximum item value is 1. The adversary can adapt later goods to earlier decisions. For every deterministic online allocator there is a sequence of exactly 106 goods with values in {0,1/24,...,1} on which some agent has PROP1 factor strictly below 9/10. This holds even if the allocator knows there will be 106 goods. A shorter secondary certificate gives strictly below 19/20 on 22 goods with values in {0,1/16,...,1}.

Du and Sun, [Online Fair Division: Pushing the Frontier of Approximate Proportionality, v2](https://arxiv.org/html/2609.13650v2#S4.SS2), Theorem 4.6, obtain an upper bound 1−1/(64·518) with at most 518 goods. Their safety-distance observation and common three-unit prefix are reused here; our change is an exact adversarial dynamic program directly in the target-α slack. Neoh and Teh, [Closing Gaps in Online Fair Division, v2](https://arxiv.org/html/2609.05310v2#S4), Theorem 4.1, give a 19/30 lower guarantee with exact predictions for arbitrary n without a known horizon; their conclusion explicitly retains the optimal-factor question. Their impossibility without any predictions is a different model. These proofs give the updated two-agent interval [2 log(3/2)/log 3, 22895/25440] ≈ [0.73814,0.89996]. No unrestricted optimum or randomized-oblivious upper bound is claimed. Recent searches by titles, arXiv IDs, exact MIV and optimal PROP1 found no primary publication claiming this specific bound; no priority claim.

## Analytic lower bound: retuning the published exponential potential

For n≥2, the standalone exponential rule guarantees n log(1+1/n)/log(n+1)-PROP1 with exact MIV, regardless of horizon. For n=2 this is 2 log(3/2)/log 3 ≈0.73814, improving 19/30. For n≥3 it is not an improvement on Theorem 4.1. This is an explicitly credited optimization of Neoh–Teh's [Appendix D, Lemma D.1](https://arxiv.org/html/2609.05310v2#A4). Their joint envy result uses an initial PROP1 potential budget of 1/2, saving the other half for the envy terms; our PROP1-only rule spends that whole budget. It neither improves nor claims their simultaneous envy guarantee.

For every agent with positive prediction p_i, each agent's first item valued at p_i is called distinguished, potentially at different times for different agents. Use tildeB_i and tildeV_i for respective cumulative assigned and arrived values that exclude that agent's own distinguished item, and let D_i=p_i+tildeV_i from time zero onward. Thus D_i treats the predicted first maximum as already present, ignoring the real item when it eventually arrives. For target ρ∈(0,1), slack s_i=(p_i+tildeB_i−ρD_i)/p_i starts at β=1−ρ. On an ordinary item set z_i=v_i(item)/p_i∈[0,1], and on agent i's distinguished item set z_i=0. Assigning to i adds βz_i to s_i; assigning elsewhere subtracts ρz_i. At termination D_i=V_i and B_i+U_i≥p_i+tildeB_i, whether the distinguished item was assigned to i or not. Agents with p_i=0 have all values zero and require no maintained state.

Put λ=log(n+1), ρ=log(1+1/n)/λ, β=log(n)/λ. Always allocate to a recipient minimizing the new potential Φ=Σ_{i:p_i>0} exp(−λ s_i), breaking ties using a fixed order. Before any allocation Φ≤n·exp(−λβ)=1. Averaged over the n possible recipients, the factor multiplying i's contribution is
```
H(z_i) = ((n−1) exp(λρ z_i)+exp(−λβ z_i))/n.
```
This is convex on [0,1], and H(0)=H(1)=1 since exp(λρ)=(n+1)/n and exp(−λβ)=1/n. So the average next Φ is at most current Φ; its minimizer maintains Φ≤1. Each summand then gives s_i≥0, which at termination proves α=nρ. The mathematical rule uses real-valued comparisons; no complexity claim for exact comparison of expressions with arbitrary real valuations is made. For rational value inputs and any fixed rational target strictly below the stated factor, a computable approximate version suffices: keep λ fixed, choose the smaller target so that initial Φ<1, and reserve half this strict initial gap for a summable series of additive choice errors. Interval evaluation of each candidate potential with suitably smaller error lets the rule choose within the required budget of the actual minimum, even on ties. This adds no complexity claim at the exact endpoint. The guarantee holds against adaptive adversaries because the stepwise update uses only the realized history and current item.

This is the sharp within-ansatz coefficient when using an unweighted sum of identical exponentials and requiring uniform per-agent averaging and Φ^0≤1. For any such parameters, t=exp(λβ)≥n is necessary from initialization with all p_i>0; testing z_i=1 gives (n−1)t^{ρ/β}+1/t≤n. Thus ρ/β≤g(log t)/log t, where g(w)=log((n−exp(−w))/(n−1)). The function g is concave, g(0)=0, and its derivative exp(−w)/(n−exp(−w)) decreases; hence g(w)/w is nonincreasing for w>0. Therefore choose t=n, as above. This is optimality only within the stated sufficient conditions, not a ceiling for other potentials or policies.

## State and transition

Let B_i be utility already assigned to i, V_i total utility for all arrived items, and U_i the maximum value of a missed item (or 0). The current PROP1 factor of i, when V_i>0, is 2(B_i+U_i)/V_i. The first three items are each worth (1,1). If all go to one agent, the other's factor is 2/3; pad the rest by (0,0). Otherwise call the recipients of two goods and one good A and B respectively (labels are only for the analysis), and U_A=U_B=1. They stay 1 because all later values are at most 1. The exact MIV prediction also always holds, regardless of which recipient got the three goods.

Fix α=p/q<1 with positive integers p,q and an integer grid denominator D. Define the integer slacks x_i = D(2q(B_i+1)−pV_i); negative slack is strict failure of target p/q. Immediately after the shared split they are x_A=(6q−3p)D, x_B=(4q−3p)D. Revealing a good (a/D,b/D), 0≤a,b≤D integers, changes the slack pair (h,l) into either
- (h+(2q−p)a, l−pb), when it goes to A;
- (h−pa, l+(2q−p)b), when it goes to B.
Both children must be winning for the adversary because every possible recipient matters. Negative slack is absorbing for the analysis: terminate and pad remaining rounds with zero-value goods; it is still negative at the announced horizon. A branch reaching negative integer slack yields factor at most p/q−1/(q D M) where M is total horizon, since V_i≤M and the first three common goods ensure V_i>0. The all-same prefix loses more than this margin for both parameter sets.

## Exact Bellman frontier

For r remaining goods let W_r be the integer slack pairs from which the adversary can force a strictly negative component at or before the horizon. This region is coordinatewise downward closed: use the same actions and pair each recipient choice across two abstract games; transitions add the same increments to both pairs. Write the region as l≤F_r(h), with F_r(h)=+∞ for h<0. Base F_0(h)=−1 for h≥0. For h≥0,
```
c = 2q − p
F_r(h) = max_{0≤a,b≤D} min(F_{r−1}(h+c a)+p b, F_{r−1}(h−p a)−c b).
```
Indeed the two terms are exactly the two upper bounds on l for the children. The array for row r has exactly r p D positions h=0,...,r p D−1. For h≥r p D, allocating all later goods to B avoids every failure if l≥0: A loses at most pD per step, while B never loses slack. Thus the omitted portion is exactly F_r(h)=−1. The sentinel +∞ occurs in at most the second term for h≥0, so there is no ∞−∞ ambiguity. Baseline −1 is always available using (a,b)=(0,0). Every greatest l exists for h≥0: allocating all goods to A is likewise safe if l≥r p D, so no +∞ frontier values for h≥0.

One replay enumerates all integer actions in the displayed finite recurrence. A second faster replay uses concavity in b for fixed a: put U=F_{r−1}(h+c a), V=F_{r−1}(h−p a); the increasing line U+pb and decreasing line V−cb intersect at (V−U)/(2q) when V is finite, so the maximizing b is one of the clipped floor or ceiling. For V infinite choose b=D. All arithmetic values (except the defined sentinel) are small integer-safe, e.g. published runs use |finite values|<100000; the division-and-floor decision in the faster variant can also be made by Euclidean division, and the primary replay uses no division inside the recurrence.

## Certificate and exact scope

| D | p/q | r | h | l | F_(r−1)(h) | F_r(h) | finite entries in rows 1…r |
|---|---|---|---|---|---|---|---|
|24|9/10|103|792|312|311|312|1,156,896|
|16|19/20|19|1008|368|357|379|57,760|

Thus the shared prefix enters the winning region at r=103 and r=19, respectively. The preceding frontier excludes the same **prefix/grid/threshold subgame**, not a shorter different construction. Choose a maximizing (a,b) on each branch and look up the resulting state. This realizes a genuine contingent adversary; no assumption that the policy is Markov is required, since both recipient choices are covered at every state. For a fixed deterministic allocator the entire sequence can instead be precomputed and fixed, giving the same worst-case bound against an oblivious adversary that knows the allocator. For a randomized allocator an adaptive adversary sees realized recipients and the same branch argument still forces failure on every realization; no randomized-oblivious inference is intended. The bounds represent a finite certificate of a universal adversarial upper bound, not exhaustive enumeration of all two-agent workloads. The printed arithmetic granularity strengthens the main upper endpoint to at most 9/10−1/25440.

Replay: `node replay-full.cjs` (all grid actions) and `node replay-fast.cjs` (concavity plus 6,048 independent brute-force unit tests of the intersection rule). Root independently reran the frontier with another implementation, finding 309, 310, 311, 312 at rows 100–103 at h=792; branch padding, both hypotheses on exact maxima, and arithmetic were independently checked.

First unresolved step: improve the two-agent analytic lower bound beyond the optimized exponential potential or analytically characterize the limiting safety region without fixing grid and horizon. These certificates alone do not do either.

