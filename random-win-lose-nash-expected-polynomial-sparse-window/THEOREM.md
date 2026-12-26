# Expected-polynomial exact Nash computation in a larger sparse Bernoulli window

Private research draft, 25 December 2026.

## Scope and theorem

Collevecchio, Lugosi, Vetta and Zhang, *Finding a Nash equilibrium of a random win-lose game in expected polynomial time*, arXiv:2510.12846v1, https://arxiv.org/pdf/2510.12846, §1.2 and conclusion §8 explicitly leave part of p(n)~c/n unresolved: their Theorem 1 proves sparse c≤1/2.598≈0.3849. Their larger-polylogarithmic window is separate. Here A,B are n×n payoff matrices with independently sampled Bernoulli(p) entries, exactly their model. We give a deterministic always-correct exact algorithm of expected polynomial BIT time for every p(n) with np(n)→c∈[0,21/20]. In particular it covers the critical mean degree c=1 and some c>1. No claim for all c, the p~c/√n gap, or other distributions.

The new ingredient is shrinking an exact rectangular fallback on zero strategies, combined with negative-association bounds conditional on a one-sided pure-equilibrium obstruction. Classical best-response polytopes, vertex enumeration and the Upper Bound Theorem are credited below. We also give a simpler pure-first probability bound extending the source's initial sparse constant.

## 1. Exact rectangular fallback

For any m×k rational bimatrix game with nonempty strategy sets, there is a deterministic algorithm in poly(input bit length)·φ^(m+k) bit operations, φ=(1+√5)/2. This bound is sufficient here. We use a vertex search, not a claim about an unproved pivot count. The positive-shift best-response polytopes and vertex labels are classic: see B. von Stengel, *Computing equilibria for two-person games*, Handbook of Game Theory vol. 3 (2002), §2.7 Theorems 2.11–2.14, https://ranger.uta.edu/~weems/NOTES6319/PAPERSONE/vonStengel.pdf. In particular his theorem 2.12 states McMullen's Upper Bound Theorem and 2.14 handles degenerate vertex-pair representation. We give explicit single-polytope enumeration with polynomial per-vertex bit bounds, including degeneracy.

Add a constant to all entries of each payoff matrix to make them strictly positive without changing equilibria. Write B for shifted column payoff matrix. Form bounded full-dimensional P={x∈R^m: x≥0, B^T x≤1}. Boundedness follows from strict positivity; a sufficiently small vector with positive coordinates satisfies all inequalities strictly. Let x be any nonzero vertex and normalize it to row strategy p=x/(sum x). Compute the pure best-response columns J against p. Solve linear feasibility for q≥0, sum q=1, supported on J, and v with (Aq)_i≤v for every row, equality for all i with p_i>0. This LP is exact rational polynomial bit-time; any solution is a Nash equilibrium. At least one nonzero vertex works: for any equilibrium p*,q*, scale x*=p*/max_j(B^T p*)_j. All zeros of x* and all tight columns selected by q* define a face of P that contains x* and excludes 0 (at least one tight column). Any vertex of that face preserves the zeros and tight selected columns, so after normalization its support is a subset of p*'s support and q* remains a best response. Hence q* passes the stated LP.

To enumerate vertices without assuming a nondegenerate input, write P as Mx≤b, with f=m+k labelled rows, after clearing denominators with positive factors so M,b integer. Set U=max(2, all absolute entries of M and b) and H=(m+1)!(U+1)^{m+1}; choose K=2(f+1)H+1 and ε=1/K. Indeed each residual polynomial below has integer coefficients bounded by H: its constant and each ε^j coefficient are determinants of an (m+1)-row bordered system, with the last column respectively b or a coordinate unit vector. The chosen K has polynomial bit-length. Perturb every RHS upward by a distinct ε^j, j=1,...,f. P_ε contains P and is bounded uniformly for 0<ε≤1/2: nonnegativity constraints give x_i bounded below, the positive shifted B constraints then bound them above (the original nonnegative form after undoing denominator row scalings). For an m-row nonsingular basis I, x_I(ε)=M_I^{-1}(b_I+(ε^i)_{i∈I}). An unused constraint residual is a polynomial in ε of degree≤f after multiplication by |det M_I|, with integer coefficients bounded by products/sums of (m+1)-order minors and entries; Hadamard or Leibniz gives bit-length polynomial in input. Its coefficient at its own ε^j is |det M_I|, nonzero. For all 0<ε≤1/K the first nonzero coefficient determines the sign (the remaining coefficient sum is strictly smaller after division by that power), uniformly over every basis/unused row. Thus no extra tight inequality at a vertex, and P_ε is simple. A vertex has rank m tight inequalities, so exactly m active labels.

Furthermore each original vertex v is represented by some feasible perturbed basis at this fixed ε. Choose a linear objective uniquely maximized at v over P (sum of its tight outward normals suffices, because their equality system fixes v). Maximize it over P_ε at vertices as ε→0. The perturbed polytopes contain P and are uniformly bounded, their limits satisfy P, and each accumulation point must maximize the objective over P, hence is v. There are finitely many bases; some basis recurs along a sequence ε→0. Its unperturbed solution equals v and sign stability makes this basis feasible at our fixed ε. Conversely any feasible perturbed basis has feasible limit in P, which is a vertex because its m independent constraints are tight.

Find a starting vertex by an exact rational LP (e.g. successively lexicographically maximize coordinate objectives on optimal faces). Use BFS on the graph of simple P_ε: dropping one of m tight constraints defines an edge direction within the m−1 remaining equalities, choosing the direction relaxing the dropped constraint; the first new constraint hit by a positive ratio test yields the adjacent vertex. Boundedness guarantees a hit. Simplicity gives exactly one new label. The graph of any bounded full-dimensional polytope is connected (e.g. generic linear objective strictly improves from each nonmaximal vertex along an incident edge), so BFS lists every vertex; store basis IDs in a deterministic balanced search tree (or equivalent exact ordered dictionary) to avoid repetitions; the logarithm of the number of keys is O(f), so the lookup overhead is polynomial. All arithmetic uses polynomial-bit rationals by determinant bounds and the polynomial-bit perturbation; neighbor computations, LP checks and dictionary operations cost polynomial per vertex. For each perturbed basis use the ORIGINAL RHS to generate x_I(0), then the preceding equilibrium LP. This works even with degenerate original P.

By McMullen UBT, the number of vertices of a d-dimensional polytope having f inequalities (possibly redundant) is at most, for d=2j, C(f−j,j)+C(f−j−1,j−1), and for d=2j+1, 2 C(f−j−1,j). Both ≤2∑_{l≥0}C(f−l,l)=2F_{f+1}=O(φ^f) by Pascal recurrence for Fibonacci numbers. The d=1 case is also covered. This proves the claimed rectangular time bound. The classical ingredients are not asserted new.

## 2. Pure equilibrium obstruction and safe deletion

Write q_n=(1−p)^n and t_n=1−q_n. In formulas below abbreviate q=q_n,t=t_n. An all-zero column of A together with an all-zero row of B gives a pure equilibrium. Therefore if no pure equilibrium exists, either A has no zero column or B has no zero row (or both). On the first branch, every all-zero B row must also be an all-zero A row: otherwise some 1 in A on that row gives a (1,0) pure equilibrium, since column player has no better column. Equivalently every A-nonzero row is a B-nonzero row. On the symmetric branch exchange player roles, including transposition.

Algorithm: first exhaustively test pure equilibria in polynomial time. If none, choose the first branch if A has no zero column, otherwise the symmetric branch (necessarily valid). Delete all zero A rows, then all B columns zero on the surviving rows. Any equilibrium on the reduced game lifts: an eliminated row had original own payoff zero everywhere, and an eliminated column has own payoff zero against all surviving rows, so neither can strictly improve against the lifted strategies, which have nonnegative payoffs. On the first branch at least one row remains (all A columns nonzero), and at least one column remains (each retained row B-nonzero). Invoke the rectangular solver and pad by zeros. For arbitrary realized matrices a pure equilibrium or one of these branches always applies. In time estimates we bound by summing the expectations over both possibly overlapping branch events, which is valid for the chosen branch.

## 3. Optional simpler pure-only improvement

The first-branch obstruction also bounds the no-PNE probability without shrinkage. Condition on Z, the number of zero B rows, Z∼Bin(n,q). A independent must have zeros on those Z rows and no zero columns. The probability of this for each A column is (1−p)^Z−q, independently over columns. Hence by symmetry P(no PNE)≤2 E[((1−p)^Z−q)^n]. The log of (1−p)^z−q is concave for 0≤z<n, with derivative at zero log(1−p)/t, so the right side ≤2[t(t+q (1−p)^(n/t))]^n. In the regime np→c>0, base tends to b(c)=t(t+q e^(−c/t)), now q=e^-c and t=1−q. This improves the source's 1/clh bound, e.g. at c=.85 b(c)<.384. This supplemental estimate is not needed for our stronger result; it quantifies the missed pure strategy cases.

## 4. Conditional negative association

For independent Bernoulli variables in a single vector, condition on at least one 1. Let Q be the probability all are zero and T=1−Q>0. If f,g are increasing functions of disjoint coordinate sets, independence before conditioning and subtracting the all-zero atom give
 Cov(f,g | not all zero)=−Q(Ef−f(0))(Eg−g(0))/T²≤0.
Thus the conditioned row is negatively associated (NA). Unconditioned product vectors are also NA. Independent NA vectors remain NA jointly: condition on one block, apply NA to the others and then to conditional expectations, which remain increasing functions of disjoint coordinates in the first block; induct. Consequently for nonnegative increasing functions f_j depending on pairwise disjoint coordinate sets, E[product f_j]≤product E[f_j] by repeated application (their products stay increasing). These elementary arguments suffice; no general negative-dependence theorem is required.

## 5. First expected bound

Suppose 0<p<1, and fix the first branch. Condition on A with all n columns nonzero, which has probability t^n. Let z be the number of all-zero A rows and h=n−z>0. For no PNE it is necessary that every one of h retained B rows is nonzero, probability t^h given A. After conditioning on this event these h rows are independent, each Bernoulli vector conditioned nonempty. A fixed entry in such a row is 1 with probability p/t. Let a=1−p/t≥0. For n≥2, 0<p<1 we have t>p and a>0. A fixed B column restricted to these h rows is all zero with probability a^h≥a^n. Denote number of these deleted columns by W. Functions φ^(−1_{column allzero}) are nonnegative increasing functions of disjoint column entry sets. By NA,
 E[φ^(−W)|A, retained B rows nonzero] ≤ [1−κ a^h]^n ≤[1−κ a^n]^n,
where κ=1−1/φ. The fallback time ≤poly(n) φ^(2n−z−W). Dropping further no-PNE constraints can only increase our nonnegative upper bound. Therefore
 E[fallback cost on first branch] ≤ poly(n) φ^(2n) t^n [max(t,φ^-1)]^n [1−κ a^n]^n,
since φ^-z t^h≤max(t,φ^-1)^n pointwise. Multiply by 2 for both branches.

As np→c>0, t→T=1−exp(−c), a^n→R=exp(−c/T). The limsup coefficient in brackets is
 F_0(c)=φ² T max(T,φ^-1)(1−κ R).
This is increasing in c>0: T increases and c/T increases since T−c exp(−c)>0, so R decreases. At c=51/50=1.02, F_0<1 (explicit certificate below). Thus all fixed c∈(0,1.02] yield an exponential-decay factor for expected fallback times, hence expected polynomial time. At c=0, t→0, and the coefficient is at most φ² t max(t,φ^-1)→0 without evaluating a^n; p=0 realizations all pure. 

## 6. Sharper bound from deletion on surviving rows

Keep a^h rather than a^n in the previous inequality. The function z↦n log(1−κ a^(n−z)) for 0≤z≤n is concave; its derivative at zero is −d_n with
 d_n=−n κ a^n log(a)/(1−κ a^n)>0.
Thus [1−κ a^(n−z)]^n≤[1−κ a^n]^n exp(−d_n z).

Condition A on all columns nonempty. The columns are independent Bernoulli vectors conditioned nonempty, so their concatenation is NA as well. Each A row zero event has probability a^n, and if u_n=φ^-1 exp(−d_n)/t≤1, its factor u_n^{1_{row allzero}} is a nonnegative increasing function of disjoint row entries. Hence E[u_n^z|A columns nonempty]≤[1−(1−u_n)a^n]^n. Combining with φ^-z t^h=t^n(φ^-1/t)^z gives for the sum of branch costs
 poly(n)·2·[φ² t² (1−κ a^n)(1−(1−u_n)a^n)]^n.

For np→c>0, d_n→D=κ R(c/T)/(1−κ R) and u_n→U=φ^-1 exp(−D)/T. On c∈[51/50,21/20] the strict bounds below show U<1, so for all sufficiently large n the NA step is valid. The limiting coefficient is F_2(c)=φ² T²(1−κ R)(1−(1−U)R). Uniformly on this interval it is strictly below 1. Together with §5 this proves the theorem, with no reliance on rates for p approaching c/n. The algorithm does not need to know p or c.

## 7. Exact rational calibration

The following rational estimates suffice and can be verified using alternating Taylor sums for exp(−x), with successive terms decreasing after the first two, or the positive-series geometric remainder bound. A separate exact Python replay verifies each inequality without floating point.

φ<1619/1000, φ^-1<619/1000, κ>381/1000: these follow by squaring rational bounds on √5. At c=51/50, 639/1000<T<640/1000; throughout c∈[51/50,21/20], 639/1000<T<651/1000. Because c/T increases, R at c=51/50 is >202/1000 (use c/T< (51/50)/(639/1000)), and throughout the larger interval R>198/1000 (use T at c=21/20 >650/1000 and the monotonic c/T). Also c/T>159/100 since it is increasing and T(51/50)<640/1000. For §5 at c=51/50, max(T,φ^-1)<640/1000 and
 F_0 < (1619/1000)^2 (640/1000)^2 (1−(381/1000)(202/1000)) <1.
For §6, D> [(381/1000)(198/1000)(159/100)]/[1−(381/1000)(198/1000)] >129/1000 and exp(−129/1000)<88/100. Therefore U<(619/1000)(88/100)/(639/1000)<853/1000. This gives
 F_2 < (1619/1000)^2 (651/1000)^2 (1−(381/1000)(198/1000))(1−(147/1000)(198/1000)) <1.
All inequalities strict; hence convergence of coefficients suffices even at stated endpoints.

## Limitations and source check

The exact source latest retrieved arXiv version is v1, 14 October 2025; targeted December 2026 primary-paper searches found no subsequent result closing this sparse interval. The existing source's sparse theorem, its two-sided all-zero pure-equilibrium sufficient condition, its stable-cycle analysis for other windows, and classical polytope machinery are credited. We claim only the expanded sparse range by the stated algorithm and analysis, not an improvement at p~c/√n or a proof for the remaining p~c/n gap. No end-to-end empirical runtime benchmark or generic vertex enumeration implementation is asserted; the algorithm is specified and complexity proved. The accompanying finite replay checks probability inequalities and perturbation/vertex facts on small exact fixtures, not asymptotic or generic optimization empirically.
