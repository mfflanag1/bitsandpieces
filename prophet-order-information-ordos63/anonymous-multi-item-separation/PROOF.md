# Values-only prophet stopping beyond two items

For independent nonnegative draws arriving in a uniformly random permutation, a stopping rule sees each value but not its label, knows the laws and the permutation distribution, and may select one draw. Use the least optimal value among the announced fixed labeled orders as the benchmark. The sharp two-draw ratio 7/8 does not extend to three draws: an exact example gives 8677833/10000000. For every number n≥20 there is an instance below 5/6, and for every n≥100 there is one below 827/1000. These are upper bounds, not sharp ratios or improvements to the public anonymous-versus-offline literature. On our examples, the announced benchmark happens to equal the offline maximum in expectation.

## Fixtures and exact calculation

With n−1 decoys, each independently equals s with probability p and 0 otherwise. The last distribution takes s with probability 1−ε and H=s+(1−s)/ε with probability ε. This distinguished draw is always a maximum and has mean 1. Its label is known in every announced labeled order, so all announced labeled optima and the offline benchmark equal 1.

| Items | p | s | ε | Anonymous optimum or exact enclosing bound |
|---:|---:|---:|---:|---:|
| 3 | 3/10 | 51/100 | 1/1000 | 8677833/10000000 |
| 20 | 3/40 | 6/13 | 1/1000 | floor(10^12 times optimum) = 831460088593 |
| 100 | 1/67 | 9/20 | 1/1000 | floor(10^12 times optimum) = 826192983583 |

The replay also includes a simple three-item example p=1/3,s=1/2,ε=1/100 whose exact optimum is 196/225.

Accept H immediately and skip zeros without loss. Let m(k,h)=p^h(1−p)^(k−h). For a particular prefix of k observations containing h copies of s and no H, its unconditional probability times n is
```
A(k,h)=(n−k)m(k,h) + h(1−ε)m(k−1,h−1).
```
For the first term, the distinguished draw can occupy any of n−k positions outside the prefix. For the second, it could have produced s in exactly h positions, leaving the other k−1 positions to the decoys. When h=0 omit the second term. Therefore the payoff from accepting s at such a prefix, in the same probability units, is sA(k,h).

Let V(k,h) be the optimal remaining payoff after rejecting the current prefix, scaled by n times the prefix's unconditional probability. With V(n,h)=0 it satisfies
```
V(k,h)=(1−s+εs)m(k,h)+V(k+1,h)+max{sA(k+1,h+1), V(k+1,h+1)}.
```
The first summand is the contribution from taking H next (its prefix extension has probability εm(k,h)/n). The second is continuation on a zero and the third the optimal decision on an ambiguous s. These use disjoint extensions, so add in unconditional units. Backward induction over the finite tree proves optimality, including against randomized policies. The optimal expectation is V(0,0)/n. The three-item stronger fixture has rows k=2,1,0 equal to [49000000,31699290,18170820], [129710000,81573990], [260334990] in common units 1/(100·1000·10³). The exact rational is 260334990/(3·100·1000·10³).

## Extension to all larger item counts

Append deterministic zero draws. A policy for the padded game can be simulated in the original by independently selecting a uniform subset of positions for the original draws, preserving their random order and inserting synthetic zeros elsewhere. The simulator feeds the padded policy only the resulting values; if it takes a synthetic zero, stop without reward. This is a valid randomized policy in the original game (at the end one can simulate any remaining synthetic zeros), so the padded optimum cannot be larger. All labeled announced optima still equal one. Thus the finite bounds extend to every larger item count; this is not an asymptotic evaluation of this DP with changing parameters.

## Sanity check and prior scope

`node replay.cjs` checks the exact thresholds with BigInt and separately enumerates every labeled order and anonymous prefix for 72 small parameter fixtures plus the stronger three-item example. The general count recursion uses O(n²) states; the small exhaustive cross-check does not enter the proof. The exact two-item theorem is separate. For the distinction between anonymous and disclosed order and a different public hard instance, see [Giambartolomei–Mallmann-Trenn–Saona, arXiv:2304.04024](https://arxiv.org/html/2304.04024#S1.SS4). No priority claim.

