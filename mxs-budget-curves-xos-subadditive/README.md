# How much can adding goods repair minimum-EFX-share fairness?

## Exact result

There are n ≥ 2 agents with equal entitlements. Put r = n−1. The recipient has a normalized monotone valuation v of the finite stock M and receives A. Suppose A meets her minimum EFX share (MXS): there is a partition X,B₁,…,Bᵣ of M with v(X) ≤ v(A) and, for every j, v(Bⱼ − D) ≤ v(X) whenever D ⊆ Bⱼ and v(X ∪ D) > v(X). This is the recipient-side positive-marginal-subset convention of Garg and Sharma (the no-envy alternative automatically implies those inequalities for goods).

Fix an integer h ≥ 1, and let b = max_{T ⊆ M−A, |T|≤h} v(A ∪ T). The exact maximum of (v(M)/n)/b over b>0 is:

| Class of valuation | Exact factor |
| --- | ---: |
| XOS (max of finitely many nonnegative additive clauses) | (2r + r/h)/n |
| Subadditive | (2r + ceil(r/h))/n |

Both factors are attained for every n and h. If b=0, then v(M)=0. The XOS upper bound needs only one nonnegative additive support at the grand bundle. The factors describe the amount by which the proportional share can exceed the best value reachable under the addition budget; their reciprocals are the guaranteed fractions of proportional share. When h=1 both equal 3(n−1)/n. When n=3 and h=3 the factors are 14/9 and 5/3 respectively.

AFTD previously proved that in the submodular, equal-weight case a single addition suffices for proportionality, so the factor there is at most 1 for every positive budget. It is exactly 1 as a supremum: take equally valued certificate piles under additive values, use A=X and subdivide outside piles into smaller goods for fixed h. In the two broader classes even allowing an arbitrarily large **fixed** budget cannot restore the exact guarantee in general. The extremal instance is allowed to change with h, not a single finite market that defeats all h.

## XOS upper bound

Choose a nonnegative additive clause c dominated by v with c(M)=v(M). Let s=v(X), x=c(X), p=b/h and call a good heavy if its c-weight is strictly larger than p. Fewer than h goods are heavy: taking any h such goods and adjoining them to A would yield value greater than b, even when some were already in A. Adjoining all heavy goods to A is therefore permitted and shows that their total c-weight is at most b.

For a rival pile whose light goods total more than s−x in c-weight, add light goods one at a time until the first subset D crosses s−x. Then c(D) ≤ s−x+p, and v(X ∪ D) ≥ x+c(D) > s. The certificate gives c(Bⱼ−D) ≤ v(Bⱼ−D) ≤ s; its total c-weight is at most 2s−x+p. For every other rival pile, count the light goods at cost at most s−x and pool only its heavy goods. If exactly j piles are pooled, the c-weight of M is at most

    (2r−j)s − (r−1)x + (r−j)p + 1_{j>0} b.

For j=0 this is at most 2rb+rp. For j≥1, use (2r−j)s+b ≤ 2rb and (r−j)p ≤ rp. This proves the bound without requiring h≤r. It also covers b=0 directly.

## Subadditive upper bound

Write a=v(A). In each rival B with a subset of strictly positive marginal over X, take an inclusion-minimal such subset D and choose g∈D. The certificate gives v(B−D) ≤ v(X) ≤ a. Minimality gives v(X ∪ (D−{g}))=v(X); hence v(D−{g}) ≤ a. If a rival contains no positive-marginal subset, v(B) ≤ v(X) by monotonicity, since v(X ∪ B)=v(X).

Cover the stock by X, at most one residual part of value ≤a per rival, at most one additional part D−{g} of value ≤a per rival, and at most r exceptional goods g. If any additional part is nonempty, absorb one into X at no cost. Otherwise only X and residual parts remain besides the exceptional goods, at most r+1≤2r parts. In either case there are at most 2r parts of value at most a, and the exceptional goods can be grouped into ceil(r/h) or fewer batches of at most h goods, each worth at most b. Subadditivity yields

    v(M) ≤ 2r·a + ceil(r/h)·b ≤ (2r + ceil(r/h))·b.

## Attaining the factors

In either example take one special label z and (2h+1)r ordinary goods. Use A=X={z} with value 1 and give every rival 2h+1 ordinary goods in the certificate. Denote the number of ordinary goods in T by k.
 
- For XOS take v(T)=max(1_{z∈T},k/h), two nonnegative additive clauses.
- For subadditive take v(T)=max(1_{z∈T},ceil(k/h)). This is monotone and subadditive: the ordinary count ceiling is subadditive and the special label's indicator for a union is at most the sum of the indicators. The max of these two nonnegative subadditive functions is subadditive.

In both cases improving on X requires at least h+1 ordinary goods, so every required deletion from a rival leaves at most h goods and value ≤1. Adding up to h goods to A never increases its value. Market values are (2h+1)r/h and 2r+ceil(r/h), attaining the two factors. For instance, n=2 and h=1 need just four goods; the best addition leaves value 1 versus proportional share 3/2.

When h does not divide r, the subadditive example cannot be XOS, also directly: for any dominated additive clause, its value on z together with any h ordinary goods is at most 1. Average over all size-h subsets of the k=(2h+1)r ordinary goods. The grand clause value is consequently at most k/h, below the rounded grand valuation. This independently isolates when the ceiling makes a strict difference.

## Prior work and scope

- [Garg and Sharma, arXiv:2502.02815v3](https://arxiv.org/html/2502.02815v3), Definitions 3 and 10, supply the certificate convention. Their Example 119 already gives a qualitative subadditive failure of EFX ⇒ PROP1. The novelty sought here is the exact worst-case factor for every n and h, not the existence of a failure.
- [AFTD OP-47](https://rainwangphy.github.io/aftd-platform/blog/2026-10-03-op-47/) provides the equal-entitlement submodular Lean proof. This package does not re-claim it; a targeted search did not locate either sharp curve above.
- The two theorems here use equal weights and this specific positive-marginal-subset EFX definition. They do not assert MXS existence, cover all other definitions of EFX, or include a Lean formalization. A next question is sharp factors for unequal entitlement vectors in these broader valuation classes.

## Replay

```sh
sha256sum -c SHA256SUMS
node replay-xos.cjs | diff - replay-xos.txt
node replay-subadditive.cjs | diff - replay-subadditive.txt
```

The XOS script checks all labeled certificate partitions, derives the minimum certificate-spend value, and checks all qualifying actual bundles on 768 deterministic profiles: n=2..4, m=0..7, 2..6 additive clauses with integer label weights 0..10, budgets 1 through m+2. It independently checks the equality construction for n=2..30, h=1..30. The subadditive script uses 480 deterministic set-cover valuations, 3–6 goods and 2–3 agents, with integer pattern costs 1..25. It enumerates certificate partitions, actual bundles and budgets h=1..4, and checks the equality family for n=2..100,h=1..12. Both scripts use exact integer comparisons and are validation, not substitutes for the proofs.

