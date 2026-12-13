# Exact upper-bound refinements for deterministic two-agent online PROP1

## Statement

Both agents have nonnegative additive valuations, the goods arrive online and must be allocated irrevocably, and each agent's exact maximum item value is announced to be 1. Even when the horizon is announced, for every deterministic algorithm there is a 112-good input giving some agent at most the fraction 206975/232064 of its proportional share, even after adding the best unallocated (to that agent) good. Additional certified endpoints are 119999/134400 at 100 goods and 33981/37760 at 59 goods. All are stronger than the previous exact 22895/25440 at 106 goods. These are upper bounds on the best worst-case guarantee, not matching lower bounds. The published lower bound 2 log(3/2)/log(3) is unchanged. No result here for randomized algorithms against oblivious adversaries.

This note refines the numerical certificates in the [earlier exact integer-frontier note](https://github.com/mfflanag1/bitsandpieces/blob/a7f983c3c211e3b64fa54662791551e0262c75f4/online-prop1-exact-miv-two-agent-bounds/PROOF.md). The shared initial three unit-valued goods follow [Du–Sun, arXiv:2609.13650v2, Theorem 4.6](https://arxiv.org/html/2609.13650v2#S4.SS2). The prior lower-bound setting is [Neoh–Teh, arXiv:2609.05310v2](https://arxiv.org/html/2609.05310v2#S4). This is a numerical strengthening using the existing proof method, not a priority claim.

## Exact game and certificate

Give three goods worth 1 to both agents. If one agent receives them all, pad with zeros: the other receives factor 2/3. Otherwise both missed a unit so their best missed item has value 1 forever. If an agent currently owns value B and has seen total V under its own valuation, slack for target p/q is D(2q(B+1)−pV). At the split, after relabeling, the slack pair is ((6q−3p)D,(4q−3p)D). Offer a pair (a/D,b/D) of values, with integer a,b in [0,D]; the possible children are
```
(h+(2q−p)a, l−pb)     or     (h−pa, l+(2q−p)b).
```

An adversary wins once a slack is negative; pad the remaining announced horizon with zero goods. Backward induction shows the winning sets are coordinatewise downward closed. For each nonnegative h let F(h) be the largest nonnegative l that is winning at a given remaining horizon, or −1 for no such l. Negative h is winning regardless of l, so use F(h)=+∞ there. The horizon-zero row has no nonnegative entries. For each next action, both children must be winning, so its upper bound on l is
```
min(F(h+(2q−p)a)+pb, F(h−pa)−(2q−p)b).
```
This expression uses the −1 sentinel consistently: integral child l<0 is automatically winning. Take the maximum over the finite action grid and clamp at −1. At fixed a, the maximum over b is at one of the two integers nearest the intersection of the two affine constraints, clipped to [0,D] (or at D if the second bound is infinite). If the preceding stored support ends at index L−1, h≥L+pD makes both child first coordinates at least L. The second child's nonnegative l then cannot win, so the row length and trimming are exact.

If (h+s,l+s) wins for an integer s≥0, use the same tree starting from the real state (h,l). Both slack increments commute with the common offset, so the real terminal slack is at most −(s+1). Since V≤M with M the announced horizon, the resulting factor is at most p/q−(s+1)/(qDM). The initially unsplit case already has factor 2/3. The adversarial tree gives a fixed input for each individual deterministic algorithm by following its assignments.

| D | p/q | M | Initial h,l | Prior/current frontier at h | s | Frontier at h+s | Bound |
|---:|---:|---:|---:|---:|---:|---:|---:|
|64|9/10|59|2112,832|830,836|2|835|33981/37760|
|96|25/28|100|8928,3552|3550,3554|1|3554|119999/134400|
|112|33/37|112|13776,5488|5477,5491|1|5490|206975/232064|

The paired frontiers exclude a shorter horizon only for that particular grid, preparation and *unshifted* target state; no global minimal-horizon or sharp-ratio claim. The earlier result and files need not be modified.

## Reproducibility

`node replay.cjs` checks the listed three frontier pairs, exact offsets and both children of every recorded winning representative; it also brute-forces the action grid on small rows to verify intersection rounding. Just one representative action at l=F(h) suffices for all smaller nonnegative l by downward closure. All computations use safe integral rows; the division by 2q only chooses candidate integers, and both branches are checked directly. No Lean formalization of these upper bounds.

