# Exact hyperplane covers on arbitrary bounded-alphabet Cartesian grids, and a binary constant improvement

## Statements and prior work

For a finite real Cartesian grid G=A_1 x ... x A_n, n>=1, define an intersection pattern to be a nonempty set of the form G intersection H for an affine hyperplane H in R^n. An exact cover of T subseteq G is a family of hyperplanes whose union meets G precisely in T. Write ec_G(T) for its minimum size and ec(G) for the maximum over T. Empty T needs zero hyperplanes.

Tom Johnston, [Exact hyperplane covers using O(2^n/n^2) hyperplanes, arXiv:2612.40891v1, 24 Dec 2026](https://arxiv.org/html/2612.40891v1), resolves Füredi's binary order-of-growth question: ec({0,1}^n)=Theta(2^n/n^2), with explicit upper 2000*2^n/n^2 for n>=3000 in Theorem 3. His Problem 5 asks whether the ratio converges to a constant and if so whether it is one. The new results here extend the order to general bounded-alphabet real Cartesian grids, and give a rigorous smaller upper bound for the binary leading constant, without claiming existence of the limit or an answer c=1. We explicitly credit Johnston's canopy, product, dependent random choice and greedy ideas; the extension uses full multivalued shattering and affine spans, and the quantitative binary refinement optimizes the density-dependent DRC argument.

The binary lower counting method was credited to Noga Alon by Aaronson–Groenland–Grzesik–Johnston–Kielak, [Exact hyperplane covers for subsets of the hypercube, Discrete Math. 344 (2021), 112490](https://arxiv.org/abs/2010.00315), and in Johnston Remark 2/Proposition 7; we use its general grid analogue. The classical Alon–Füredi theorem concerns missing one point, including finite Cartesian grid extensions (see [Covering the cube by affine hyperplanes, Eur. J. Combin. 14 (1993), 79–83](https://kam.mff.cuni.cz/~ksemweb/clanky/AlonFuredi-covering_the_cube.pdf)); it is distinct from arbitrary subset worst-case counts. The full-shattering bound used below is the standard multivalued Karpovsky–Milman extension of Sauer–Shelah ([Coordinate density of sets of vectors, Discrete Math. 24 (1978)](https://doi.org/10.1016/0012-365X(78)90197-8)), including Alon's prior nonhomogeneous coordinate-density form ([On the density of sets of vectors, Discrete Math. 46 (1983), 199–202](https://www.cs.tau.ac.il/~nogaa/PDFS/Publications/On%20the%20density%20of%20sets%20of%20vectors.pdf)); we give a self-contained induction, not a new shattering theorem. Targeted searches for arbitrary-grid exact covers found one-point and binary results but no matching general-grid order theorem; no priority assertion.

**Theorem A.** Let 2<=|A_i|=q_i<=Q, for fixed integer Q>=2, and N=product q_i. As n increases,

ec(G) = Theta_Q(N/n^2)

uniformly over the sizes and the actual real coordinates. In particular arbitrary real q-ary product grids, for every fixed q>=2, have exact-cover worst case Theta_q(q^n/n^2). More quantitatively there are absolute c,C>0 such that for n>=C Q^2 log Q log(n+1),

N/[n log_2(N+1)] <= ec(G) <= C Q^3 log Q N/n^2.

Here and below log is natural except when base 2 is specified. The constants are not optimized.

**Theorem B.** For G={0,1}^n, writing N=2^n,

limsup_{n->infinity} ec(G) n^2/N <= 6400/(189 log 2) < 49.

This is a strict quantitative improvement over the source's constant 2000, and is only an upper bound towards the source's exact leading-constant question. Section 4 gives an independent density-dependent DRC upper bound below 152; Section 5 improves it by optimizing the author's explicitly described alternative XOR-cube approach.

## 1. Full shattering and grid canopies

Coordinatewise translate and scale each A_i so its smallest value is 0 and its second-smallest is 1. This invertible affine transformation preserves exact hyperplane covers and ensures every nonzero coordinate in the grid is at least 1. Call a set J of coordinates fully shattered by U subseteq G if its projection onto J is the entire product of those coordinate alphabets (not just two arbitrary values per coordinate).

If U has full shattering dimension at most d (largest |J|), then

|U| <= sum_{J subseteq [n], |J|<=d} product_{i notin J}(q_i-1).      (1)

For self-contained proof, project the fibers U_a of the last coordinate. Let V be their union and W their intersection. Then |U|<= (q_n-1)|V|+|W|, because each tuple outside W is in at most q_n-1 fibers. The shattering dimension of V is at most d, and that of W at most d-1: any fully shattered J in W is fully shattered together with the last coordinate in U. Induction on n gives (1), with d<0 interpreted as empty U (every nonempty family shatters the empty set), d>=n trivial, and the usual zero-dimensional empty-product convention. This proves the nonuniform Karpovsky–Milman bound.

After dividing by N, the right-hand side of (1) is P(Z<=d) for a sum Z of independent Bernoulli variables of parameters 1/q_i. Its mean is at least n/Q. By the standard exponential Chernoff bound, P(Z<=E Z/2)<=exp(-E Z/8)<=exp(-n/(8Q)). Consequently if U has density strictly greater than exp(-n/(8Q)), it fully shatters at least floor(n/(2Q)) coordinates. Indeed if its dimension were smaller, (1) and the tail bound would contradict this density. (We will only use this statement when the floor is positive.)

On any fully shattered set of v>=1 coordinates J, select v points of U whose projections are the v unit vectors, one per coordinate. Call such a set P a canopy (the source does this for binary cubes). Its affine span meets the full grid exactly in P: writing any point in the span as sum_{j in J} lambda_j p_j with sum lambda_j=1, its coordinates on J are lambda_j. Membership in G forces these to be nonnegative, and any positive value is at least 1. Therefore exactly one lambda_j is 1 and the rest zero. The points are affinely independent (indeed linearly independent), and the span has dimension v-1<n. There exists an affine hyperplane containing the span but avoiding all grid points outside it: the vector space of affine-linear functions vanishing on the span has positive dimension, and each unwanted point imposes a proper linear subspace of functions vanishing there. A finite union of proper linear subspaces over R cannot cover this vector space. Choose a nonzero function outside that union; it is not a nonzero constant since it vanishes on P. This gives the required intersection pattern. This span argument is the extra ingredient that works even for nonsymmetric, unevenly spaced real alphabets; no two-arbitrary-values shattering is assumed.

If P and R are intersection patterns in coordinate subgrids, then P x R is an intersection pattern in their product grid. If their defining affine functions are f and g, choose a scalar lambda !=0 avoiding the finitely many values -f(x)/g(y) where g(y)!=0. Then f(x)+lambda g(y)=0 on the product grid exactly when f(x)=g(y)=0.

For rational input coordinates, hyperplanes for canopies and their products can even be chosen rational with polynomial encoding length in the list of coordinate alphabets and n. In normalized coordinates define f_0=sum_{j in J} x_j-1 and, for each nonprivate coordinate i, f_i=x_i-sum_{j in J}p_{j,i}x_j. Their simultaneous zeros are the canopy span. Clear all denominators of these expressions on rational grid inputs using a common positive integer denominator, and bound all integer evaluations in absolute value by an integer B>=1 (triangle inequality using maximum coordinate magnitudes suffices). Its bit length is polynomial in the input since products of denominators have additive bit lengths. Combine the cleared functions with coefficients 1,K,K^2,..., where K>2B+1 is an integer. Any nonzero integer evaluation at the highest nonzero index dominates all preceding terms in absolute value, so their combination vanishes exactly when all vanish. Coefficient bit length is O(n log K) plus the input denominator bits. The same domination construction with two cleared functions gives product hyperplanes. Transforming back preserves rationality and polynomial encoding length. This is an explicit encoding result once the canopy is found, not a polynomial search-time assertion for finding canopies.

## 2. A dense-set pattern theorem for arbitrary grids

Let L>=1 and T subseteq G have |T|>=N exp(-L). We prove that an absolute c>0 exists such that whenever

n>=C Q^2 L log Q,                                               (2)

T contains an intersection pattern of size at least c n^2/(Q^3 L log Q). Fix sufficiently large absolute C; the following conservative constants suffice, with no need to optimize them.

Split into m=floor(n/2), s=n-m coordinates. The sizes of the factor grids are N_A,N_B, with 2^m<=N_A<=Q^m and similarly for B. Regard T as edges of a bipartite graph on these grids with density delta>=exp(-L). Choose independently with replacement d=floor(m/(64 Q L)) random vertices of the right grid, and let U be their common neighborhood in the left grid. By convexity of y^d on [0,1] (degrees normalized by N_B),

E|U| >= N_A delta^d >= N_A exp(-m/(64Q)).

Take a=floor(d s/(64 Q m log Q)); condition (2) with sufficiently large C ensures d>=m/(128 Q L)>0, a>=d s/(128 Q m log Q)>=n/(49152 Q^2 L log Q)>0 (using s>=m and m>=n/3). Also a<=floor(m/(2Q)), since s<=2m, d<=m/(64QL) and Q>=2. Call an a-element subset of U bad if its common right-neighborhood size is less than N_B exp(-s/(16Q)). Every fixed bad candidate has probability at most exp(-d s/(16Q)) of appearing in U. Hence the expected number of bad a-subsets is at most

N_A^a exp(-d s/(16Q))
 <= exp(a m log Q-d s/(16Q)) <= exp(-3d s/(64Q)) <=1.

There is an outcome with |U| - (# bad subsets) >= N_A exp(-m/(64Q))-1. Remove one vertex from each bad subset (if still present), yielding U' of at least this size, every a-subset of which has the required common neighborhood. Under (2) take C large so m>=128Q; then N_A exp(-m/(64Q))-1 >= N_A exp(-m/(32Q)) (indeed the difference of the two exponential terms before subtracting 1 exceeds 1 by N_A>=2^m). Thus U' has density greater than exp(-m/(8Q)). By (1) and the tail observation, it contains an a-point canopy P. Its common right-neighborhood has density at least exp(-s/(16Q)), hence fully shatters at least floor(s/(2Q)) coordinates, giving a canopy R of b=floor(s/(2Q)) points, b>=s/(4Q)>=n/(8Q). Their product is an intersection pattern contained in T, of size

ab >= n^2/(393216 Q^3 L log Q).

This proves (2)'s claim, with absolute constants. We use a general fixed-Q statement; when Q grows, the displayed condition and dependence are explicit rather than uniform fixed-q asymptotics without restrictions.

## 3. Exact-cover upper and lower on general grids

Apply the dense-pattern theorem greedily to the remaining subset as long as its size u>=N/n^3, with L(u)=max(1,log(N/u))<=3 log n. The stated condition n>=C Q^2 log Q log(n+1) ensures (2) at every such step; increasing C absorbs the factor 3. Each chosen pattern lies entirely in the current remaining set, so the hyperplanes chosen cover precisely their removed points in the original grid. The final <N/n^3 points have singleton covers by §1 (or a generic hyperplane through each point).

At a step removing Delta points from u, the pattern bound gives

1 <= (393216 Q^3 log Q/n^2) L(u) Delta.

Since L(v) is nonincreasing in v, the right-hand product L(u) Delta is at most the integral of L(v) from u-Delta to u. Sum over steps. Extending the integral to all v in (0,N] only increases it, and

int_0^N max(1,log(N/v)) dv = (1+1/e) N.

The final N/n^3 term is absorbed into the stated O(Q^3 log Q) coefficient. This proves the upper bound in Theorem A.

For the lower bound, every nonempty hyperplane intersection P is determined by an affine basis of at most n of its points: aff(P) subseteq its hyperplane, so G intersection aff(P)=P. Fix a deterministic ordering and one basis per pattern, represented by an ordered list padded with a blank symbol to length n. The total number of possible such lists is at most (N+1)^n; the empty pattern can be represented by the all-blank list, which is not used for nonempty patterns. The number of possible exact unions of at most k patterns (allow repetitions and empty patterns for padding) is at most ((N+1)^n)^k. There are 2^N different subsets. Taking k=ec(G) yields k n log_2(N+1)>=N. Since 2<=q_i<=Q implies log N is between n log2 and n log Q, the fixed-Q upper and lower prove the sharp order.

The dense-pattern size order is also sharp up to fixed-Q constants. For integer u=|T| and L=log(N/u)>0, a uniformly random u-subset contains a fixed p-point pattern with probability at most (u/N)^p=exp(-Lp) (by the without-replacement product). There are at most (N+1)^n patterns. A union bound for patterns with p>n log(N+1)/L gives failure probability strictly less than 1, so some u-subset has no larger pattern. This is the general-grid analogue of Johnston's Proposition 7, not a new binary observation. For fixed Q the order n^2/L matches §2 wherever its density and size assumptions apply.

## 4. Improving the binary leading constant by density-dependent entropy

We now specialize to the binary grid, using base-two density parameter L=log_2(N/u)>=0. The binary entropy function is H(x)=-x log_2 x-(1-x)log_2(1-x), for 0<x<1. The standard entropy bound sum_{j<=xm} binom(m,j)<=2^{mH(x)} for x<=1/2 follows by comparing terms in the binomial expansion with Bernoulli parameter x (or the standard binomial tail entropy inequality). Combined with (1), it guarantees a fully shattered set of size at least floor(xm) in any family larger than 2^{mH(x)}.

For 0<alpha,x,y<1 with x,y<1/2 and 0<beta<1, suppose

H(y)<beta,       H(x)+L0 alpha x /((1-beta)(1-alpha)) <1.          (3)

Then for any L<=L0, an arbitrary set of density at least 2^(-L) contains a pattern of size at least

(alpha(1-alpha)xy - o(1)) n^2.                                   (4)

Proof: split into m=floor(alpha n), s=n-m coordinates, take a=floor(xm), b=floor(ys). In dependent random choice take d=ceil(a m/((1-beta)s))+1 right samples. The expected left common neighborhood size is at least 2^{m-Ld}. A bad subset of size a is one with fewer than 2^{beta s} common neighbors; the expected number of these is at most 2^{a m-d(1-beta)s}<=1. After deletion of one vertex per bad subset we have a left family of at least 2^{m-Ld}-1 points, and all its a-subsets have sufficiently many common neighbors. The strict margin in (3) implies, uniformly for L<=L0, that this family has more than 2^{mH(x)} points for all sufficiently large n (since Ld/m <= L0 alpha x/((1-beta)(1-alpha))+o(1)). Its canopy of size a has common right neighborhood of size >=2^{beta s}>2^{sH(y)}, with canopy of size b. Their product proves (4). These are the source DRC and canopy methods with optimized choices.

Use the following exact rational choices; all decimals in this table are terminating rationals, not rounded proof assumptions. The row with right endpoint L0 is used for the interval beginning at the preceding endpoint (starting at zero). Each has strict inequalities (3).

 L0    alpha   x      y      beta
 1/8   .334    .265   .310   .895
 1/4   .309    .235   .290   .870
 1/2   .281    .205   .270   .843
 3/4   .267    .185   .260   .828
 1     .256    .170   .255   .821
 3/2   .239    .155   .240   .797
 2     .230    .140   .235   .788
 3     .210    .125   .225   .771
 4     .193    .115   .220   .762
 6     .178    .100   .210   .743
 8     .166    .090   .205   .733

For the tail L>=8 up to 3 log_2 n take alpha=1/4, x=1/(6L), y=1/4, beta=5/6. The same argument is uniform in this tail: d=ceil(a m/((1-beta)s))+1, hence Ld/m<=1/3+O(log n/n). Also H(x)<=H(1/6)<2/3 and H(1/4)<5/6; the strict margins are fixed, and a and b tend to infinity uniformly. Thus throughout the tail the guaranteed pattern size is at least (1-o(1)) n^2/(128L).

Define the positive coefficient g(L) to be 1/[alpha(1-alpha)xy] in each tabulated interval, and 128L for L>8. It is nondecreasing (direct rational comparisons in the table; at the last boundary 128*8 exceeds the last row coefficient). For any remaining density u/N>=n^(-3) the uniform guarantee from the finite table plus tail is at least (1-o(1)) n^2/g(log_2(N/u)). The same greedy integral argument as in §3, with final singleton count N/n^3=o(N/n^2), gives

limsup ec(G)n^2/N <= int_0^1 g(log_2(1/v)) dv
 = sum_j C_j (2^(-L_{j-1})-2^(-L_j))
   +128 * 2^(-8) (8+1/log 2),                                  (5)

where C_j are the exact rational coefficients of the rows and L_0 at the start of the sum is 0. The tail integral is elementary: int_0^{2^-8} 128 log_2(1/v) dv =128*2^-8(8+1/log 2).

The table's strict entropy inequalities and the bound that (5) is less than 152 have an exact rational certificate. Here is a reproducible method, implemented in the bounded replay. For any positive rational z, evaluate

log z = 2 sum_{h=0}^{K-1} [((z-1)/(z+1))^(2h+1)/(2h+1)] + R_K,
|R_K| <= 2 |(z-1)/(z+1)|^(2K+1) / [(2K+1)(1-((z-1)/(z+1))^2)].

This follows by integrating the geometric series for 2/(1-t^2); it holds for either sign of t, |t|<1. Take K=100 and use exact rational interval evaluations of the two entropy terms, dividing by a positive interval for log 2. Each upper bound for H(x) proves the second inequality in (3), and each upper H(y) proves the first; the tail inequalities are checked the same way. For L_j=p/q in lowest terms, enclose 2^(-L_j) between two consecutive multiples of 10^(-8) using binary search and the exact integer comparison a^q 2^p versus (10^8)^q. Use the upper bound for the preceding power, lower bound for the next power, and lower log 2 in the positive tail term of (5). The resulting rational upper sum is strictly less than 152. No numerical optimization is relied on: the displayed terminating rationals are the entire certificate data, and the inequalities follow from the stated elementary error bounds and exact rational arithmetic. This establishes the independent DRC bound below 152. The next section improves it further.

## 5. A stronger binary constant from the source's disjoint-support XOR method

Johnston §1 under "Use of AI" explicitly describes an alternative original proof based on shifts of disjoint support giving an XOR cube and then a canopy. We credit that method entirely. The following is a quantitative optimization of that approach, in particular retaining density dependence for every subset size. It yields the stronger constant in Theorem B.

Let T subseteq {0,1}^n have density delta=2^(-L), with 0<=L<=3 log_2 n, and assume n sufficiently large. Write ell=max(L,n^(-1/4)), c_n=-log_2(1-1/n). All subsequent error terms are uniform in this L range. Choose P=2^k to be the largest power of two at most n/[4(ell+c_n)], and put z=P(ell+c_n)/n. Thus 1/8<z<=1/4, k=O(log n), and P tends to infinity uniformly.

We produce shifts v_0,...,v_{k-1} with disjoint nonempty supports. At stage i designate a fresh coordinate block of size

s_i = ceil(2^i(ell+c_n) + log_2 n).

The total of these block sizes is at most

(P-1)(ell+c_n)+k(log_2 n+1) <= z n+O(log^2 n),

so disjoint blocks can be designated in advance. Write T_0=T and T_{i+1}=T_i intersection (T_i+v_i), where addition is modulo 2 coordinatewise. Let delta_i=|T_i|/2^n. We maintain the lower bound -log_2 delta_i<=2^i(ell+c_n)-c_n, valid for i=0 since L<=ell.

To choose v_i, average |T_i intersection (T_i+v)|/2^n over all shifts v supported on the designated block, whose group has size q=2^{s_i}. This average is at least delta_i^2 by Cauchy–Schwarz: for each fixed assignment of other coordinates, average intersections over all shifts equal the square of that fiber's density, then average those squares. The zero shift contributes exactly delta_i. The average over nonzero shifts is therefore at least

(q delta_i^2-delta_i)/(q-1)
 >= delta_i^2 (1-1/(q delta_i)) >= delta_i^2(1-1/n),

because the chosen block size gives q delta_i>=n by the induction bound. Hence some nonzero supported shift achieves this, and -log_2 delta_{i+1}<=2(-log_2 delta_i)+c_n, proving the maintained bound. By induction on the intersections, for every x in T_k all P points x+sum_i epsilon_i v_i belong to T.

Let S denote the union of all designated blocks and m=n-|S|. Fix one assignment x0 to S for which the fiber U of T_k on the remaining coordinates has density at least delta_k (by averaging fibers). Thus |U|>=2^(m-P(ell+c_n)), while m>=n(1-z)-O(log^2 n). In particular

log_2 |U|/m >= 1 - z/(1-z) - o(1).

The XOR orbit C={x0+sum_i epsilon_i v_i restricted to S} has P distinct points, since each shift has nonempty disjoint support. Its affine span in real coordinates intersects the binary grid on S exactly in C: write its points as x0+sum_i t_i u_i, where u_i is the signed real difference obtained by flipping x0 on support of v_i. The u_i have disjoint nonempty supports. On a coordinate toggled by u_i the binary constraint forces t_i to be 0 or 1, independently for each i; other coordinates stay fixed. This also proves affine independence of the directions. We do not require C itself to lie in a hyperplane of the S factor (it might be its whole factor).

Choose the following canopy proportion x according to z, with endpoints treated by either adjacent row. All decimals are exact rational numbers.

 z lower   z upper   x
 .125      .1325     .270
 .1325     .140      .260
 .140      .150      .250
 .150      .160      .245
 .160      .180      .230
 .180      .200      .210
 .200      .220      .195
 .220      .240      .180
 .240      .250      .170

Each row has H(x)<1-z_upper/(1-z_upper), strictly. By the entropy bound and (1), U therefore has a canopy R of b=floor(x m) points, uniformly for all sufficiently large n. Each product point in C x R belongs to T by the intersection invariant. Its affine span is aff(C) x aff(R): one inclusion is immediate, and for the reverse multiply affine coefficients of the two coordinates to express their pair as an affine combination of product points. It meets the full binary grid exactly in C x R by the two span properties; it is proper, because aff(R) has dimension b-1<m. Consequently a generic affine hyperplane through this span gives an exact intersection pattern, as in §1.

Its size is

P b >= (z(1-z)x - o(1)) n^2/(ell+c_n).

Indeed ell lies between n^(-1/4) and 3 log_2 n, so k<= (5/4)log_2 n for large n, the sum of all ceiling and log-sample overheads is O(log^2 n), and b>=x[(1-z)n-O(log^2 n)]-1. Dividing Pb by n^2/(ell+c_n), equivalently multiplying b/n by z, bounds the uniform coefficient loss by O(log^2 n/n).

For z in each row, z(1-z) increases on the entire interval, so the exact rational minimum of the nine products z_lower(1-z_lower)x is 189/6400, attained in the first row. The strict entropy inequalities for these nine rows follow by the same rational logarithm remainder certificate given in §4 (K=100); the smallest margin is positive and finite. Thus for every L in the stated range we guarantee a pattern of size at least

(189/6400 - o(1)) n^2/(max(L,n^(-1/4))+c_n).                     (6)

Now greedily remove such patterns while the remaining size u>=N/n^3, so L=log_2(N/u)<=3 log_2 n. The reciprocal numerator factor max(L,n^(-1/4))+c_n is nondecreasing as u decreases. The same integral comparison as §3, plus o(N/n^2) leftover singleton hyperplanes, gives

limsup ec({0,1}^n)n^2/N
 <= (6400/189) lim_{n->infinity} int_0^1 [max(log_2(1/v),n^(-1/4))+c_n] dv
 = 6400/(189 log 2) < 49.

The integral limit follows from pointwise convergence and the integrable majorant log_2(1/v)+2 for sufficiently large n, or direct integration. The last bound follows, for example, from the certified rational lower bound on log 2 in §4: (49*189) log 2 >6400. This proves Theorem B. It is a partial numerical advance on Problem 5, using the author's own alternate proof mechanism with explicit improved constants and a density integral; it does not assert a limiting coefficient or optimality.

## Scope

The arbitrary-grid theorem is uniform for bounded alphabet sizes and actual real coordinates; it does not give a sharp asymptotic leading constant for general grids or a uniform fixed-q statement for all rapidly growing alphabet sizes. The binary bound is only a smaller upper bound on the limsup, not a solution of the source Problem 5 (existence and value of the limiting constant remain open here). Johnston's original binary order and DRC/canopy strategy, his explicitly described alternative XOR-cube construction, and earlier lower counting argument, are fully credited. No claim of polynomial-time search for the minimum covers or of a new original binary order theorem.
