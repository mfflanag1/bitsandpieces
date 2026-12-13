# The exact anonymous two-item comparison with biased arrival

## Statement

Two independent nonnegative integrable values X,Y are drawn from known laws P,Q. The order is chosen independently of their draws, with public probability p that X comes first. At each arrival only the realized value is visible, not its source label. The decision maker may stop once and take the value, or irrevocably pass. Let R_p be the optimal expected reward in this experiment. Let W be the smaller optimal expected reward in the two labeled, announced fixed orders, for the same laws.

For each fixed 0<p<1 and each instance with W>0,

    R_p/W > 1 - p(1-p)/(sqrt(p)+sqrt(1-p))^2.

The right side is the exact infimum over the laws. At p=1/2 the infimum is 7/8. At p=0 or 1 the order is revealed by its degeneracy, R_p≥W, and equality is possible. No claim is made for three or more hidden labels. The finite-support examples are witness laws; the lower theorem covers all independent nonnegative integrable laws, including unbounded support.

[ORdős #63](https://ordos-problems.github.io/problems/random-order-vs-worst-case-known-order.html) asks the uniformly random versus worst announced comparison and does not settle whether incoming source labels are observable in the intended model. This note isolates the hidden-label variant. [Giambartolomei–Mallmann-Trenn–Saona, §1.4](https://arxiv.org/html/2304.04024#S1.SS4) distinguish disclosed and anonymous order using a different benchmark (the expected offline maximum). The older [prophet-order note](https://github.com/mfflanag1/bitsandpieces/tree/64f5e3bfce429f491f94b40c9e387f75b3b41e6e/prophet-order-information-ordos63) gives a 15/16 anonymous example and a separate positive result with labels. Neither source is used as a priority claim for this bound.

## Loss due to missing label

The realized second value can always be taken if the first is rejected. Relabel the variables so EX≤EY; relabel p to 1−p as needed, which does not affect the asserted bound. If EY=0 then W=0. Otherwise divide values by b=EY and let t=EX/EY, so the means become t and 1. Write P,Q for the rescaled laws. The two labeled fixed-order optima U=E max(X,1) and V=E max(Y,t) are each at least 1. Revealing the first label in the mixed order has value L=pU+(1-p)V≥W.

With respect to a common dominating measure ν=P+Q, the conditional gains from accepting the first observation x rather than waiting come from the two signed densities p(x−1)dP/dν and (1−p)(x−t)dQ/dν. This follows from independence conditional on the latent first label. Optimizing the sum instead of each contribution separately loses exactly the smaller opposing gain on t<x<1, and loses nothing elsewhere. More explicitly, for real numbers u,v the difference max(u,0)+max(v,0)−max(u+v,0) is zero when the signs agree, and min(|u|,|v|) otherwise. Thus L−R_p is the mass M of the measure m supported on (t,1) with density

    min[p(1−x)dP/dν, (1−p)(x−t)dQ/dν].

If t=0, P is concentrated at zero; if t=1, the conflict interval is empty. Both give M=0. If 0<t<1 and M>0, domination implies

    ∫ x/(1−x) dm ≤ p t,       ∫ 1/(x−t) dm ≤ 1−p.

Put w=(∫ x dm)/M. Jensen for the two strictly convex functions on (t,1) gives

    M ≤ min{p t(1−w)/w, (1−p)(w−t)}.

For any w∈(0,1), maximize this last minimum over t∈[0,w]. The first term increases with t and the second decreases, so their intersection is optimal and gives

    M ≤ p(1−p) w(1−w)/(p+(1−2p)w).

The reciprocal of the w-dependent fraction is p/w+(1−p)/(1−w), at least (sqrt(p)+sqrt(1−p))^2 by Cauchy–Schwarz. This bounds M by the asserted deficit. Equality would require both moment bounds saturated, including the second Jensen and total-Q bound. Strict convexity then puts m entirely at one point w, and equality in ∫1/(x−t)dm≤1−p puts Q entirely at that point too: the dominated measure (x−t)^(-1)m must be all of (1−p)Q on the interval and Q must have no mass outside it. This contradicts EY=1 since w<1. Thus M is strictly below the deficit, including the cases M=0. In normalized units W≥1, and R_p=L−M≥W−M, so the strict relative lower bound follows.

## Sharp examples

Fix 0<p<1, put u=sqrt(p), v=sqrt(1−p), w=u/(u+v), t=uv/(u+v)^2. Let X equal w with probability t/w=v/(u+v) and zero otherwise. Independently let Y equal w with probability 1−ε and w+(1−w)/ε otherwise, for 0<ε<1. Its mean is 1; the mean of X is t. X≤1 and Y≥w>t, so U=V=W=1. The sole conflicting overlap is at w, and the two full weighted bounds there coincide: p(t/w)(1−w)=(1−p)(w−t). The Y atom removes a fraction ε of the second gain, so the normalized ratio is exactly

    1 − (1−ε) p(1−p)/(sqrt(p)+sqrt(1−p))^2.

Let ε decrease to zero. In particular, at p=1/2 the ratio is exactly 7/8+ε/8.

## Checks and limits

A separate uniform-order derivation was independently checked; this note uses Jensen's inequality to obtain the stronger biased result. Replay checks exact integer reward identities and the algebraically equivalent squared inequality at five rational biases over a full small grid, plus rational-square sharpness witnesses. It is regression evidence, not a finite proof of the arbitrary-law theorem. A source search by problem, benchmark, and hidden-label terminology did not locate the same exact benchmark ratio; no priority claim. The many-item hidden-label problem remains outside this result.
