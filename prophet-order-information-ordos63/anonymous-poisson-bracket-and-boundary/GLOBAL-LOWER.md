# Uniform bound in the shared-value Poisson model

Independent decoy marks of common value s arrive as a homogeneous Poisson process at rate λ≥0 on [0,1]. Independently the distinguished draw D arrives at uniform time, taking s with probability r=1−ε or H=s+(1−s)/ε with probability ε. Assume 0≤s≤1 and 0<ε<1. Arrivals reveal times and values, not labels, and one may accept at most one. Both the offline and announced labeled-order benchmarks equal 1. This is a restricted model.

## Compact rate certificate
With u remaining and h ordinary positives seen, use the signed continuation F_h in the accompanying threshold proof and K_h=λ exp(λu) F_h. Then K_h(0)=−s h r and
```
K'_h(u) = λ(1−s)exp(λu) + λ max(0,K_(h+1)(u)).
R = s + K_0(1)/(λ exp(λ)).
```
To bound uniformly in r, use initial lower value −s h. At count cap use just the integral of the first term (the second is nonnegative). All true K_h are increasing in u, so their positive parts admit lower left endpoint sums. Each term in such a sum can in turn be bounded below by either zero or any known lower function for that endpoint. Choose a branch at each step once and keep that choice frozen for every s in [0,1]. Induction yields an affine lower function of s, independent of how the choices were found.

In the replay the lower function for K_h is represented as (1−s)U_h−s V_h: U_h is rounded down and V_h up. At final division the upper enclosure of exp(λ) is used for the positive coefficient and the lower enclosure for the negative coefficient. Two frozen branch sets produce two lower affine functions for R. Their maximum is convex and its minimum on [0,1] is at an endpoint or the interior crossing where the slopes straddle zero; these candidates are evaluated with directed integer arithmetic. Floating computations choose candidate branch sets and subdivisions only; every accepted cell is independently certified by integer bounds. The Taylor upper remainder used for exp(δ) is at most twice the first omitted term: all grid parameters have δ small enough that ratios in the remainder are at most 1/2.

For rates λ and μ, couple by adding a Poisson process of rate |λ−μ| to the lower-rate process. Off coincident paths each reward lies between zero and the realized D, independent of whether added marks occur, with mean one. A policy from either rate can be used at the other by keeping its decisions on arrival histories, so the value is 1-Lipschitz since the noncoincidence probability is ≤|λ−μ|. Therefore deduct the maximum distance from the cell's rate midpoint. The exact returned cells partition [31/64,11], with 2,741 accepted dyadic cells, and each resulting lower bound is at least 0.8244. Coverage is checked in integer rate units. The finite subdivision is a certificate across the entire continuum of (λ,s,ε), not just evaluations at a grid.

## Analytic tails
At λ≤31/64, the first-positive policy gives s+(1−s)A with A=∫_0^1 exp(−λt)dt≥1−λ/2+λ²/6−λ³/24 >79/100. Waiting only for a jackpot gives at least 1−s. The greater of these two lower bounds is ≥100/121>0.8244. At λ≥11, always take a jackpot and accept an ordinary positive only after time 17/20. The base coefficient on s is at least 1−(17/20)exp(−3λ/20)>83/100, and the jackpot coefficient on 1−s is ≥17/20 because D may fall before that time. The degree-four Taylor lower bound for exp(33/20) already exceeds 5. At s=0 take the only possibly positive mark; at s=1 take the first positive. Thus R≥0.8244 in the entire stated family.

## Finite homogeneous corollary
With n≥1,000 total draws and all decoy probabilities p equal, the value is at least 0.8244−71.5/n. For interior p put λ=np/(1−p). In the compact rate range, split time into n bins and condition on no decoy in D's bin and at most one in every other bin. Then the finite and Poisson experiments agree after within-bin uniform jitter, with failure probability ≤(λ+λ²/2)/n≤71.5/n. Their payoffs differ on failure by at most D, whose conditional mean remains one.

For λ≤31/64 the finite first-positive policy has A_n=(1/n)Σ_(j=0)^(n−1)(1−p)^j≥(1/n)Σ_j exp(−λj/n)≥A(λ), and the same analytical lower bound works. For λ≥11 accept H at all times, and accept only ordinary positives after j=ceil(17n/20) slots. The lower coefficients are 1−(j/n)(1−p)^(n−j) on s and j/n on 1−s. Since n−j≥.149n, j/n≤.851 and log(1+11/n)≥11/n−(11/n)²/2, the power is ≤exp(−1.62)<1/5 (use the degree-five Taylor lower bound). Hence the value exceeds 0.8244. If p=0 take the only possibly positive draw, and if p=1 wait for H or accept the last draw. No lower bound for unrestricted finite anonymous stopping is implied.

For model context see [Giambartolomei–Mallmann-Trenn–Saona](https://arxiv.org/html/2304.04024#S1.SS4), which distinguishes disclosed and anonymous arrival. No priority claim.
