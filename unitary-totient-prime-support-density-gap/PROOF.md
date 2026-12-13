# Near-complete prime support is impossible for large unitary-totient-multiperfect integers

## Statement and source scope

Write φ*(N)=∏_{p^e∥N}(p^e−1), and h(N)=N/φ*(N). There exist absolute constants ε>0 and X₀ such that, whenever N>1 and φ*(N) divides N with X=P⁺(N)≥X₀,
```
#{p prime : p≤X, p does not divide N} ≥ ε π(X).
```
No restriction is needed on the sizes or patterns of the exponents. We do not assert an explicit cutoff. The proof is by excluding a sequence with X→∞ and omission fraction o(1); a failure of a uniform ε and X₀ would give such a sequence by taking ε=1/j and X₀=j. This does not solve the full search for all φ*-multiperfect N, nor the separate Subbarao conjecture about φ*(N) dividing N−1.

Source: [Yamada, An analog of perfect numbers involving the unitary totient function, arXiv:1806.00647v2](https://arxiv.org/pdf/1806.00647v2), Theorem 1.3, §5 pp. 18–21, excludes sufficiently large initial unbroken prime supports using arbitrary exponents. We adapt its shifted-prime/sieve argument to arbitrary holes of density tending to zero; the new step is a second-moment estimate catching prime-modulus incidences removed by small arbitrary deletions. Yamada's Theorems 1.1 and 1.2 give different bounds on prime factor counts and sizes. Recent source searches for the title/arXiv ID, unitary totient, almost-consecutive supports and deletion density did not locate an identical statement. The separate [2026 paper on the Subbarao condition](https://www.tandfonline.com/doi/abs/10.1080/00150517.2026.2638774) concerns N−1, not this condition. No priority claim.

## Notation and standard estimates

Assume a counterexample sequence as above. S is the set of prime divisors of N, O is the complement among primes at most X, and #O=o(π(X)). Write F_q=Σ_{p∈S}1_{p≡1 mod q}, for prime q≤X, and κ=1/1000. Call q good if F_q≥κ X/(q log X), and bad otherwise. Since every factor p−1 divides p^{e_p}−1, it follows that ∏_{p∈S}(p−1) divides φ*(N), hence N. Thus e_q≥F_q (take e_q=0 if q∉S). For N>1, integer h(N)>1, so log h≥log 2. On a good q≤X^(1−b) for fixed b>0 the exponent is at least κ X^b/log X, making its total contribution across all such q to log h=o(1).

We use PNT and Mertens' prime sums; in particular Σ_{X^u<q≤X^v}1/q=log(v/u)+o(1) for fixed positive u<v, and Σ_{q≤Y}(log q)/(q−1)=log Y+O(1) (an o(log Y) error also suffices). Write Π_q=π(X;q,1). Bombieri–Vinogradov in prime-counting form, as in Yamada Lemma 5.1, gives Σ_{m≤X^{1/2−a}}|π(X;m,1)−π(X)/φ(m)|≪_A X/(log X)^A for any fixed a>0 and fixed A, using the usual X^{1/2}/log^B X range. Brun–Titchmarsh gives Π_q≤2X/((q−1)log(X/q)).

We also use Yamada's uniform two-prime upper-bound sieve (36), (37), (38). In detail, for q>X^{1−b} and p=uq+1≤X with p,q prime, 2≤u≤X^b once q is odd and large. The number of such q for a fixed u is ≪ (ψ(u)/u)(X/u)/log²(X/u), with an absolute implied constant, ψ(u)/u=∏_{ℓ|u}(1+1/ℓ). This is the (36) bound stated there, and a standard two-linear-form upper sieve. The divisor identity ψ(u)/u=Σ_{d|u} μ²(d)/d gives Σ_{u≤A}ψ(u)/u²≪1+log A by summing over d and using Σ1/d²<∞. Multiply the resulting bound on the number of (p,q) pairs by log X to get
```
Σ_{q>X^{1−b}} Π_q log q ≤ C (b + 1/log X) X/(1−b)²,
```
with absolute C. Choose a fixed b∈(0,1/4) small enough that the right side is <X/8 for large X. Use a=b/256 throughout, and Y=X^{1/5}.

## 1. Bad primes below X^{1/2−a} carry only o(1) reciprocal mass

Let B be the bad prime moduli q≤Y and M=Σ_{q∈B}(q−1)⁻¹. Draw p uniformly from the primes at most X and let Z=Σ_{q∈B}1_{p≡1 mod q}. Bombieri–Vinogradov for all q≤Y, and all products of distinct q,r≤Y²<X^{1/2−a}, gives E Z=M+o(1) and Var Z≤M+o(1), uniformly in B. Indeed the sum of normalized errors for individual q is O(log^{1−A}X); for ordered distinct q,r the same bound holds up to factor 2 by unique factorization. The main term in the ordered second moment is M²−Σ_{q∈B}(q−1)⁻², with the diagonal E Z. Centering the actual expectation introduces error o(1) since M=O(log log X) and one may take A≥4.

On the event p∈S, E[Z·1_S]=Σ_{q∈B}F_q/π(X)≤2κM for large X. Let η=#O/π(X)=o(1). On O, split Z as E Z plus its centered difference and use Cauchy–Schwarz:
```
(1−2κ)M−o(1) ≤ E[Z·1_O] ≤ η(M+o(1)) + √(η(M+o(1))).
```
This forces M=o(1): if M≥δ>0 infinitely often, divide by M and the right side tends to zero on that subsequence. Hence Σ_{bad q≤Y}1/q=o(1).

For Y<q≤X^{1/2−a}, full-deficient moduli with Π_q<π(X)/(2(q−1)) contribute o(1) to Σ1/q by Bombieri–Vinogradov. Any remaining bad q loses at least π(X)/(3q) incidences when passing from the full primes to S, since F_q≤2κπ(X)/q. But
```
Σ_q (Π_q−F_q) log q = Σ_{p∈O} log rad(p−1) ≤ #O log X = o(X).
```
As log q≥(1/5)log X, each such missing row costs at least π(X)log X/(15q), and their reciprocal sum is o(1). The claim follows.

## 2. Middle good primes carry a uniform reciprocal saving

The total weighted incidences ΣF_q log q = Σ_{p∈S} log rad(p−1) is (1+o(1))X. First, PNT gives Σ_{p≤X}log(p−1)=(1+o(1))X, and excluding O loses o(X). The correction from powers, making explicit the difference between the full logarithm and the distinct-prime weighting used in Yamada's Eq. (27) (his leading asymptotic is unaffected), is
```
Σ_{p≤X}(log(p−1)−log rad(p−1)) = Σ_{q^j≤X,j≥2} π(X;q^j,1) log q = o(X).
```
Powers q^j≤√X contribute O(X/log X) by Brun–Titchmarsh and the convergent series Σ_{q,j≥2}(log q)/φ(q^j). Powers q^j>√X contribute o(X) using π(X;q^j,1)≤X/q^j and the vanishing tail of the convergent series Σ_{q,j≥2}(log q)/q^j. Quantitatively, for q>X^{1/4} bound the geometric tail by 2/q², and for q≤X^{1/4} bound it by 2/√X per q; the result is O(X^{3/4}log X). It is safe to upper bound the actual modulus range q^j≤X−1 by X.

For q≤X^{1/2−a}, use F_q≤Π_q, Bombieri–Vinogradov, and the weighted Mertens estimate to bound total weight by (1/2−a+o(1))X. For q>X^{1−b}, the sieve gives at most X/8. Bad moduli in the remaining middle range contribute at most (κ+o(1))X by the threshold and Σ(log q)/q≤(1+o(1))log X. Therefore good middle primes contribute at least X/4 for sufficiently large X. For each such q, Brun–Titchmarsh gives F_q log q≤4X/(bq), since log(X/q)≥b log X and q−1≥q/2. It follows that Σ_{good middle q}1/q≥b/16.

## 3. Contradict the integer ratio

log h is Σ_{q∈S}−log(1−q^{−e_q}). For good q≤X^{1−b} the contribution is o(1) as noted above. For bad small q≤X^{1/2−a} it is o(1) since −log(1−1/q)≤2/q and Step 1. For the remaining primes, all q>X^{1/2−a}, replace −log(1−q^{−e_q}) by the upper bound 1/q+O(1/q²); the summed error is o(1). Take the reciprocal mass of *all* such primes through X, even absent ones, and subtract the good middle mass already handled:
```
log h ≤ log(1/(1/2−a))−b/16+o(1)
      = log 2−log(1−2a)−b/16+o(1)
      ≤ log 2 + b/64 − b/16 + o(1).
```
The last inequality uses a=b/256 and −log(1−2a)≤4a. This contradicts log h≥log 2, proving the theorem. The savings are derived before any choice of the counterexample omission fraction beyond η→0. The proof is analytic and has no numerical search dependency.


## Reproducibility controls

`node replay.cjs` checks Yamada's 12 displayed examples directly by exact BigInt evaluation, verifies their shifted-prime incidence lower bounds, and verifies algebraic valuation, prime-power correction, deletion budget, and first/second-moment counting identities on eight small support fixtures. It checks selected and omitted incidence separately at the level of integer prime products, without floating logarithms. The arithmetic controls do not verify analytic input theorems, produce an explicit cutoff, or search for new φ*-multiperfect numbers.
