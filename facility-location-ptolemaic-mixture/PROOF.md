# A sharper approximation bound for the Proportional–Global Pair mixture

## Results and scope

Let P draw one reported location by choosing an agent uniformly and then a second agent with probability proportional to its distance to the first. Let G draw an unordered pair of agents with probability proportional to the separation of their reports. Each chosen pair gives the two facility locations, and the social cost is the sum of nearest-facility distances. M_λ chooses P with report-independent probability λ and G otherwise.

1. On any metric space in which the optimal pair is attained, Proportional has expected cost at most `(4−κ₀h) OPT`, where `κ₀=4√6−9` and h is the dispersion of [Ma and Peng, Definition 2.4](https://arxiv.org/html/2608.09061v1). Combining their Theorem 3.3 gives a universal mixture upper bound `max(3+λ,4−κ₀λ)`. At `λ₀=1/(4√6−8)` this yields `3+1/(4√6−8)=3.5561862178…`, improving the earlier 11/3 guarantee over Ptolemaic metrics (including Euclidean spaces). The mechanism is strategyproof in expectation on Ptolemaic spaces by their Corollary 3.2; we do not extend that incentive claim to general metrics.
2. For profiles with at most three distinct occupied sites, in any metric, the exact worst-case frontier over this class is `max(3+λ,4−(4√3−6)λ)`. In particular, the class-wide optimal ratio is `(74+4√3)/23=3.5186175318…`, uniquely achieved as a choice of mixing weight by `λ*=(5+4√3)/23`. Equality in the worst case is a supremum over profiles/metrics; it need not hold in an individual fixed metric or finite profile. Matching lower constructions are the known line profiles of Ma and Peng, Appendix D.6; the new assertion is the matching upper on noncollinear three-site profiles. The same upper holds asymptotically for an arbitrary fixed finite number of locations with vanishing outlier mass relative to two heavy sites.

[Jianhao Jia, Theorem 9](https://arxiv.org/html/2608.19633#S6) already proves the exact frontier for ALL line profiles, without restricting support; credit that result. Jia's proof uses an order-specific routing gain and median count pairing. Our general-metric upper uses Jia's generic weighted-service Lemma 11 and fixed-anchor Base estimate from Lemma 12, but discards routing and obtains a different aggregate improvement. The exact frontier over all Euclidean/Ptolemaic profiles, and optimal strategyproof mechanisms beyond this fixed mixture, remain open here. Targeted literature search did not locate the general-metric κ₀ bound; no priority claim.

## All-metric Proportional improvement

If OPT=0 there are at most two occupied sites and both mechanisms attain zero. Otherwise take any attained optimal pair, assign agents to nearest facilities, and scale their mutual distance δ to 1. The facilities are distinct and each is a strict nearest facility of some agent. Indeed if a facility is redundant, leaving the other unchanged and moving the redundant one onto a report with positive service cost strictly improves the optimum. Both clusters are therefore nonempty. For each cluster, its facility minimizes its within-cluster service cost, since improving that cost while leaving the other facility fixed would improve the two-facility objective. Put `Q=Σ_i c_i min(c_i,1)`, where c_i is the agent’s nearest-center distance, so `h=Q/OPT`.

Fix one cluster A with m agents and optimal service cost C, and let cluster B have ℓ agents and optimal service cost C'. For an A anchor i, let `D_i=Σ_{j∈A}d(i,j)`, `E_i=Σ_{j∈B}d(i,j)`, `S_i=D_i+E_i`. Write F_i for expected Proportional cost conditioned on this anchor. Weighted service within either cluster K with center o and cost C_K, when one selected facility z is fixed, satisfies
```
Σ_{j∈K} d(z,j) Σ_{k∈K} min(d(z,k),d(j,k)) ≤ 3 C_K Σ_{j∈K}d(z,j).
```
Indeed for an unordered pair set x=d(z,j)≤y=d(z,k), u=d(j,k), r_j=d(j,o), r_k=d(k,o). The contribution is `x min(y,u)+y min(x,u) ≤ 2xu+min(x,u)^2 ≤3xu ≤3(yr_j+xr_k)`. For the first inequality the cases are u≤x, x<u≤y, and y<u, using y−x≤u. Sum over pairs. This is Jia's Lemma 11, whose proof here uses only metric inequalities.

Separating whether the second facility lands in A or B, bounding cluster A service for an A second facility either by the anchor alone or the weighted lemma, gives
```
S_i F_i ≤ min(3CD_i,D_i²)+2D_iE_i+3C'E_i.
F_i ≤ 2D_i+3C'−Base(i)/S_i,
Base(i)=max{D_i(D_i+3C'),D_i[2D_i−3C+3C']}.
```
This is the routing-free version of Jia's Lemma 12. Set `Gain(A)=Σ_{i∈A}(4C−2D_i+Base(i)/S_i)` and define Gain(B) symmetrically. Summing the anchor bounds gives
```
n(4OPT−P) ≥ ℓ C+Gain(A)+m C'+Gain(B).
```
If C=0, all D_i in A vanish and the A contribution and its target are zero. Otherwise let `ρ=C/m`, `β=ℓ/m`, `z=c_i`, `t=z/ρ`, `x=D_i/C`, `η=C'/C`, and `w=β(t+1/ρ)`. Optimality of the cluster median and triangle inequalities give `1≤x≤1+t` and `S_i/C≤x+w+η`. With `b(x)=x²` on 1≤x≤3 and `b(x)=x(2x−3)` after, `Base(i)/C²=b(x)+3ηx`. Thus `Base(i)/(S_i C)≥b(x)/(x+w)`: multiplying denominators reduces the η correction to `η(3x(x+w)−b(x))≥0`, since b(x)≤2x².

For fixed w the derivative of `4−2x+b(x)/(x+w)` is `−(x²+2xw+2w²)/(x+w)²` up to 3 and `−(2w²+3w)/(x+w)²` thereafter. Therefore one can substitute x=1+t for a lower bound. Writing `A(t)=(1+t)²` for t≤2 and `(1+t)(2t−1)` thereafter, and using `Σ_i t=m` to cancel `Σ_i(2−2t)=0`, yields
```
(ℓ C+Gain(A))/C ≥ Σ_{i∈A}[βt+A(t)/(1+(1+β)t+β/ρ)].
```
For t=0 the needed inequality per term is immediate. For t>0 write `ρ=z/t`. The scalar inequality is
```
βt+A(t)z/[(1+(1+β)t)z+βt] ≥ (1+β)κ₀t min(z,1).
```
After subtracting the right-hand side, the left side is concave on [0,1], nondecreasing on [1,∞), and has limit βt at zero. So it suffices to check z=1. Dividing by t(1+β), this asks
```
(β+A(t)/(t(1+(1+2β)t)))/(1+β) ≥ κ₀.
```
For fixed β the derivative with respect to t of the A fraction is negative up to 2, since its numerator there is `(1+t)[t−1−2ct]` with c=1+2β. Above 2 the derivative has numerator `(2−c)t²+2ct+1`. If c≤2 it stays positive; if c>2 it has just one positive root, a maximum. Thus the infimum is bounded by checking both t=2 and t→∞.

For a proposed constant K the two checks reduce to these quadratic numerators, respectively:
```
8(1−K)β²+(6−14K)β+9−6K
2(1−K)β²+(1−3K)β+2−K.
```
At K=399/500 the first has positive leading coefficient and discriminant `4(K²+78K−63)<0`; moreover `399/500>κ₀` because `4899²=24000201>96·500²`. At K=κ₀ the second has positive leading coefficient and discriminant `K²+18K−15=0`. This proves the scalar inequality. Summing gives `ℓ C+Gain(A)≥nκ₀ Σ_{i∈A}c_i min(c_i,1)`; do the same for B. Then `P≤4OPT−κ₀Q`. The result is homogeneous, so scaling back recovers the original h and costs. Since G≤(3+h)OPT by Ma–Peng, linear interpolation and h∈[0,1] prove the stated mixture guarantee.

## Exact three-site frontier

For three occupied sites with masses A,B,C, an optimal facility pair can be taken at two reports even if arbitrary off-report facilities are allowed. Every outcome groups at least two occupied sites x,y at a common nearest facility and costs at least `min(m_x,m_y)d(x,y)`; the minimum of that bound over pairs is attained by omitting the lighter member of a minimizing pair and opening at the other two sites. Label a chosen optimum’s two retained sites A,B and omitted site C. Scale their separation to 1, let `a=d(A,C)≤b=d(B,C)` (interchange retained labels as needed), `t=A/B`, `c=C/B`, `p=min(1,a)`, `q=min(1,b)`, `v=bp/a`. OPT=Ca. Directly summing the three pairs and the three anchor choices yields normalized costs
```
G = (1+q+v)/(1+ca+cb/t)
P = [t(1+q)/(1+ca)+(1+v)/(1+cb/t)+t(q+v)/(ta+b)]/(t+1+c).
```
Both are no greater than their c→0 expressions `G∞=1+q+v`, `P∞=1+(tq+v)/(t+1)+t(q+v)/[(t+1)(ta+b)]`, term by term. For fixed t, optimize any nonnegative mixture as follows:

- If a≤b≤1, then G∞=1+2b and `P∞=1+b+2tb/[(t+1)(ta+b)]`, both increasing with b. Thus take b=1, feasible by the triangle inequality.
- If a≤1≤b, then `G∞=2+b`, `P∞=1+(t+b)/(t+1)+t(1+b)/[(t+1)(ta+b)]`, with `1≤b≤1+a`. When ta≥1 the derivative in b of P∞ is nonnegative. When ta≤1 P∞ is convex in b, as `∂²_b P∞=2t(1−ta)/[(t+1)(ta+b)^3]`. In both cases it suffices to check b=1 and b=1+a. At b=1, `G∞=3`, `P∞=2+2t/[(t+1)(ta+1)]≤4`. At b=1+a, `G∞=3+a` and `P∞=2+a/(t+1)+[t/(t+1)](2+a)/(1+(t+1)a)` is convex in a on [0,1]. The endpoint a=0 gives G∞=3,P∞≤4. At a=1, G∞=4 and `P∞=2+(4t+2)/[(t+1)(t+2)]≤10−4√3`, maximized at `t=(√3−1)/2` by differentiation.
- If 1≤a≤b then set u=b/a∈[1,2]. G∞=2+u depends only on u; `P∞=1+(t+u)/(t+1)+[t/(t+1)](1+u)/[a(t+u)]` decreases in a. Thus (a,b)=(1,u) provides an upper bound and falls in the preceding case.

The two endpoint bounds give the exact frontier upper. For matching lower values one can use the concentration and spread-out families in Ma–Peng Appendix D.6, whose exact enumeration is also replayed below. Supports of size one/two contribute zero exactly. No collinearity assumption is needed for the upper, though the maximizing families lie on the line.

A useful limiting extension: fix two distinct sites with populations both Θ(L), and a fixed finite set of other distinct sites with total positive population m_L=o(L). Distances are fixed. Evaluating at the two heavy sites gives OPT≤V=Σ_outliers mass·distance-to-nearer-heavy-site=Θ(m_L). Any candidate within this upper bound needs distinct facilities each within O(m_L/L) of its heavy site. Triangle inequality then bounds the optimum below by V−O(m_L²/L), whether or not it is attained. To first order in m_L/L, pairs with both facilities at heavy sites give V; a pair with one outlier and one heavy site contributes only the uncovered heavy population at leading order; pairs with two outliers have total contribution O(m_L²/L) for both rules. More explicitly, each heavy anchor’s normalization differs from its heavy-only value by O(m_L), and each outlier anchor’s does too; these heavy-only denominators are Θ(L). After division by V, the remaining expressions are the V-weighted average of the previous single-outlier G∞,P∞ contributions with error O(m_L/L). Thus `limsup SC(M_λ)/OPT≤L(λ)` in this class even with changing outlier population shares.

## Replay scope

An exact small deterministic replay verifies component expectations against the closed forms and mixture bounds on actual finite metrics. The analytical proof, not the finite replay, supplies coverage of all metrics with attained optimum and of the three-site class. No universal matching lower bound beyond the already published line bound is claimed.
