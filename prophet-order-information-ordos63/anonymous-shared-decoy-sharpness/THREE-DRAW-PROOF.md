# Sharp shared-decoy family

Two independent decoys are in {0,s} with arbitrary probabilities a,b of s. Independent D is s except for probability ε of H=s+(1−s)/ε. Three items are uniformly permuted; observe values, not labels, accept at most one. D is always a maximum and has mean 1, so the offline and every announced labeled-order optimum are exactly 1. The sharp infimum of the anonymous optimum over this family is f(p*)/3 ≈ 0.8676512196668, where f(p)=3−3p+7p²−5p³+p⁴ and p*=(11−√73)/8. Take a=b=p*, s=2p*−p*² and ε→0. The fresh finite witness a=b=307/1000, s=519751/10^6, ε=1/10^6 has optimum 867651302870299333/10^18 (<0.867652). Not sharp over arbitrary distributions; does not solve unrestricted [ORdős #63](https://ordos-problems.github.io/problems/random-order-vs-worst-case-known-order.html). [Giambartolomei et al.](https://arxiv.org/html/2304.04024#S1.SS4) distinguishes disclosed and anonymous models; no priority claim.

Proof: Skip zero and accept H. Hold the no-H branches of a deterministic policy fixed as ε varies; there are finitely many such policies. Conditional on the distinguished position and no earlier stop, if D=s the expected payoff from then on is at most s (only decoys remain); if D=H it is H. Thus the ε-dependent reward is (1−ε) times that ordinary reward plus 1−s+εs and has nonnegative slope. The max commutes with taking the limit at ε=0. The boundaries s=0,1 give optimum 1.

Put A=(a+b)/2 and B=ab, so max(0,2A−1)≤B≤A². In units of three times the unconditional payoff, limiting continuations after the first zero or s and the root payoff are
```
V10=(1−s)(1−A)+(1−2A+B)+max{s(1−B),(1+s)(A−B)}.
V11=(1−s)A+(1+s)(A−B)+max{s(B+2A),(1+2s)B}.
F = 1−s+V10+max{s(1+2A),V11}.
```
Ordered decoy-pair masses for 00, 01/10, 11 are 1−2A+B, A−B, B. After a two-slot prefix with h copies of s, its two-decoy mass times 1+hs is the sum of jackpot and last s payoffs: h+1 possible ordinary D placements when the last observation is s and one jackpot placement when last is H. Middle-slot stop masses for prefixes 01 and 11 are 1−B and B+2A, and first-slot s mass is 1+2A, all in the same scaling. This gives the recursion. A=0 or 1 has optimum 1 (D only positive when A=0; wait for H, otherwise take final s, when A=1).

For 0<A<1, the breakpoints in s are t=B/(2A−B)≤u=(A−B)/(1−A)≤w=2A−B. For t≤u, the cross-product difference 2A²−2AB+B²−B decreases with B and at B=A² equals A²(1−A)². For u≤w, the difference is A(1−2A+B)≥0. At root V11≥2A−B+2sA, with equality for s≥t. The four slopes of F are −2+2A, −2+4A−B, −1+3A−B, 3A−B. Minimize at t,u,w.
- At t, F=3−2B(1−A)/(2A−B), decreasing in B. B=A² gives a minimum of 4√2−3 over A, by maximizing A(1−A)/(2−A) at A=2−√2.
- At distinct t<u<w, u can minimize only if −1+3A−B≥0, hence A≥1/3. F=3−B+(−2+4A−B)(A−B)/(1−A) has B derivative (1−4A+2B)/(1−A)<0 on that allowed range. B=A² gives u=A and 3−2A+3A²−A³≥3−2/(3√3) (set z=1−A, minimize 3−z+z³). Coincident endpoints are covered at t or w.
- At w, F=3−A+(−1+3A−B)(2A−B). For A≤11/50 it is at least 3−3A+6A²−2A³≥2.609104, since the cubic decreases there and the coefficient is at least the negative number −1+3A−A². For A≥11/50 its B derivative is ≤1−5A+2A²<0. At B=A² the value is f(A), with derivative (A−1)(4A²−11A+3) and unique minimum p* in [0,1]. It wins as f(0.3)=2.6031.
- Replay: `three-draw-replay.cjs`. Exact six-order tree, 8,125 grid comparisons and ε-monotonicity checks, plus finite witness. First open extension: decoys with different positive values.
