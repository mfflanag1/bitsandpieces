# Anonymous stopping with a fixed dominant draw and rare ties

**Exact asymptotic theorem.** In each instance take (n) mutually independent nonnegative integrable draws, a uniformly random order independent of the draws, and a stopping rule that sees values and positions but no labels. Let (D) be a fixed draw that dominates every other draw (X_i) almost surely, and assume (0<E[D]<infty). Define (pᵢ = P(Xᵢ = ess inf D)). For sequences with (n → ∞) and (maxᵢ pᵢ → 0), the infimum of the limiting inferior optimal ratios to (E[D]) is exactly (C), the infimum of the homogeneous shared-value Poisson model used in the previous package. That package brackets (C) between 0.8244 and 0.8246331175138078072310110. This is not a result for persistent ties or for instances without a fixed dominant draw.

Here and below the optimal ratio is a supremum over stopping rules; randomization does not increase it. The benchmark is both the offline maximum expectation and the value in every announced labeled order (wait for (D)).

## 1. Reduction to a common positive symbol

Normalize (E[D]=1) and let (s = ess inf D). Independence and dominance imply (Xᵢ ≤ s) a.s.: if (P(X_i>s)>0), some (t>s) has (P(X_i>t)>0), and (P(D<t)>0), contradicting dominance by independence. At (s=0) all decoys are zero and waiting for a positive is exact. If (D=s) a.s., stop at the first (s). Otherwise the decoys become (0,s) symbols, with (s) occurring with probability (p_i), and (D) is represented by (s) or a higher symbol with reward (M=E[D | D>s]). The stopping rule in this simplified game lifts with identical expectation: ignore observation magnitudes below (s), and condition on hitting the high (D) symbol, whose acceptance decision then does not depend on the realized magnitude. The simplified optimum lower-bounds the original optimum.

## 2. Direct comparison below rate 11

Put (λ=∑ᵢ pᵢ). Couple the finite positive-decoy count (K) with (P ∼ Poisson(λ)) with failure at most (∑ᵢ pᵢ²); independently couple each Bernoulli to its corresponding Poisson, whose total variation distance is (p_i(1-e^{-p_i})). Conditional on (K) and the distinguished draw's slot, the (K) positive-decoy slots are uniform among the remaining slots. In continuous time the (P) positives have iid uniform times, as does (D), independently. Divide the unit interval into (n) bins. On (K=P) and distinct bins for all points, copy bins to positive slots and (D)'s slot. On failure, draw the finite slots from the required uniform distribution for (K). On success the distribution of bins conditional on (K) is already that uniform distribution, so this preserves each marginal.

A continuous rule can be used on the finite stream by assigning fresh uniform within-slot times to observed positives; on the success event the continuous jitters already have this product distribution. A finite rule can be used in continuous time by delivering the first positive in each bin immediately, ignoring further positives there, and delivering zeros at empty bin ends. Both simulations are online and agree on the success event. A zero can always be ignored as a stopping choice. The error in either direction is at most the failure probability, because both payoffs lie between zero and the dominant draw, of conditional mean one independent of the coupling event. Expected colliding decoy pairs are (λ^2/(2n)); the distinguished-point collisions contribute (λ/n). Thus the original optimum is at least

**C − ∑ᵢ pᵢ² − (λ + λ²/2)/n.**

In particular for (λ ≤ 11) this is at least (C − 11 maxᵢ pᵢ − 71.5/n).

## 3. All larger rates, uniformly

Take the high symbol whenever encountered, and the first ordinary positive in the last k = ceil(3n/20) slots. The rule reaches a high D, conditional on D being high, with probability at least 1−k/n. It earns at least the baseline s whenever a positive appears in the final k slots. The high symbol's extra reward has total expectation 1−s, so expected payoff is at least


**s[1 − (1−k/n) exp(−λk/(n−1))] + (1−s)(1−k/n).**

Indeed, a tail without positives requires (D) to be outside the tail; conditional on that, the decoys there are a uniform (k)-subset. Write (qᵢ = 1−pᵢ). For any fixed sum of the (q_i), the mean product on a uniform (k)-subset is maximized when all (q_i) are equal. To see this, choose a maximizer of smallest sum of squares on the compact feasible set. For a pair with fixed sum, the sum of products is an affine function of their product with nonnegative coefficient; averaging the pair weakly increases the objective and strictly decreases the sum of squares unless equal. Thus the conditional no-positive probability is at most (1−λ/(n−1)) to the power k, which is at most exp(−λk/(n−1)).

For (λ ≥ 11), the first coefficient is at least (1-(17/20)exp(−33/20)>0.83) (the first five terms of the exponential series exceed 5). The second is at least (0.85−1/n ≥ 0.825) for (n ≥ 40). As (C<0.825), the uniform finite lower bound (C − 11 maxᵢ pᵢ − 71.5/n) holds for every (n ≥ 40), without bounding (λ).

## 4. Sharp asymptotic upper bound

Fix an interior Poisson parameter point with rate (λ) and identical high-symbol law. Use independent identical decoy contacts of probability (λ/(n-1)) for sufficiently large (n), at value (s), and zero otherwise. These finite laws have a fixed dominant (D), and the comparison in section 2 applies regardless of (λ); its error tends to zero at fixed rate. Thus the finite optimal ratios converge to that parameter point's Poisson value. Taking the infimum over points proves sharpness without assuming attainment. If parameter endpoints are included in the definition of (C), use the same continuous extension as in the previous package.

## Verification and attribution

The analytic proof is for all independent integrable distributions under the stated dominance and rare-contact hypotheses, not just tested inputs. Run `python3 replay.py` for independent small finite regressions of the bin and product-sum claims and an exact check of the high-rate numerical inequality. The `C` interval is inherited, not recomputed by this replay. Prior work: Maxwell Flanagan's [anonymous stopping entry and published Poisson package](https://github.com/mfflanag1/bitsandpieces/tree/26fcd1a477121a04c7c333ac320187ab5797d8e3/prophet-order-information-ordos63); this note extends its homogeneous sparse comparison to heterogeneous decoys with arbitrary laws at and below the dominant draw's lower support endpoint.
