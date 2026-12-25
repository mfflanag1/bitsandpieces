# Mutual divisibility roots: structural exclusions and counting asymptotics

Private research draft, 25 December 2026. The general Conjecture 3.3 remains open.

## Statement and scope

Let A(n)={a integer: 1≤a<n, n divides a²−1, a divides n²−1}. Cherukupally, arXiv:2603.17434v2 (https://arxiv.org/pdf/2603.17434), Conjecture 3.3 asks whether |A(n)|≤3 for all n. Set U_0(t)=0, U_1(t)=1, U_{j+1}(t)=tU_j(t)−U_{j−1}(t), and G_i(t)=U_{i+1}(t). The source already proves the orbit parametrization, gives CRT root counts and an average estimate, and establishes initial-index disjointness G_2/G_3. We rederive the parametrization and initial disjointness to make the refinements self-contained; the main new partial results below are the complementary-root restriction, broader G_2 collision exclusions, and sharpened counting asymptotics. No claim of priority or solution of arbitrary collisions.

For n≥3, write R(n) for the number of residues mod n solving a²=1. Then |A(n)|≤1+R(n)/2. In particular Conjecture 3.3 holds whenever R(n)≤4 and for all powers of 2 (exactly three for n=8; otherwise at most two).

For k,l≥3, G_2(k)≠G_i(l) if i≥3 is even, if i=3, or if l is odd. In particular an orbit collision involving G_2 and another index can only involve an odd i≥5 and an even l.

For every fixed integer J≥2, as X→∞,
 sum_{2≤n≤X} |A(n)| = 2 floor(X) − 3 + sum_{i=2}^J X^{1/i} + O_J(X^{1/(J+1)}).
Moreover, both #{2≤n≤X:|A(n)|=3} and #{2≤n≤X:|A(n)|≥3} equal X^{1/2}+X^{1/3}+O(X^{1/4}), while #{2≤n≤X:|A(n)|≥4}=O(X^{1/4}). These do not assume the conjecture.

## Complementary roots

If 1<a<b=n−a<n and both qualify, then b divides n²−1 and therefore a²−1, while n divides a²−1. As gcd(n,b)=gcd(n,a)=1, nb divides a²−1. But nb>a²−1>0. Contradiction. For n≥3, complementation on modular roots has no fixed point: n=2a would contradict gcd(n,a)=1 except n=2. The trivial pair {1,n−1} both qualify; at most one in every other pair qualifies. This proves the bound. The CRT count (already in source) for n=2^α m, m odd, is 2^{ω(m)} times 1,2,4 according as α≤1, α=2, α≥3; in particular all R≤4 cases are resolved. For pure powers 2^α, α≥3, the only other roots are h±1 with h=2^{α−1}. Since n=2h is ±2 mod h±1, divisibility forces h±1 to divide 3. Thus exactly n=8 admits its nontrivial root 3. For n=2 there is one element of A, and n=1 has none.

## Orbits

Given 1<a<n and a≠n−1 with both divisibilities, gcd(a,n)=1 and z=(a²+n²−1)/(an) is a positive integer. Since (n−a)²>1, z>2. Then r=za−n=(a²−1)/n is an integer with 0<r<a, and a²+r²−zar=1. This is the same pair equation at a smaller positive pair. Continue until singleton lower endpoint 1; its partner must be z. Reversing yields the pair (G_{i−1}(z),G_i(z)), i≥2. Conversely recurrence preserves the pair equation and strict growth for z≥3, so each such pair qualifies. For fixed n distinct orbit representations give distinct a because z is unique from (a,n) and the sequence is strictly increasing. Thus |A(n)|=2+#representations for n≥3.

## Initial disjointness (elementary alternative to prior source)

G_2(k)=k²−1 and G_3(l)=l³−2l. Equality implies k²=(l−1)(l²+l−1). The factors are coprime since the second equals 1 modulo l−1. Both would be squares, but l²<l²+l−1<(l+1)² for l≥2.

## Exclude every further even index against index 2

Fix l≥3 and omit it from notation. Let α+β=l, αβ=1, α>1>β>0, and V_m=α^m+β^m. Binet gives V_m=G_m−G_{m−2} for m≥2 and
 G_{2m}+1=G_m V_m
by U_{2m+1}+1=U_{m+1}(α^m+β^m), which follows directly from Binet. Consecutive U terms coprime by Euclid. Hence gcd(G_m,V_m)=gcd(U_{m+1},U_{m−1})=gcd(U_m l−U_{m−1},U_{m−1})=gcd(l,U_{m−1}). Mod l the U sequence is 0,1,0,−1 periodically, so this gcd is 1 for m even and l for m odd. If m even, V_m=V_{m/2}²−2 is strictly between two consecutive squares (V_{m/2}≥3), ruling out G_{2m}+1 square.

If m odd≥3, both G_m and V_m are divisible by l and their quotients coprime. The square product after division by l² forces U_{m+1}/l to be square. But with r=(m+1)/2, squared Binet roots give U_{2r}(l,1)/l=U_r(l²−2,1). For r=2, l²−2 is nonsquare; for r=3, (l²−2)²−1 nonsquare. For r≥4 invoke Mignotte–Pethő, *Sur les carrés dans certaines suites de Lucas*, J. Théorie des Nombres de Bordeaux 5 (1993), 333–341. Their precise published theorem is that the Lucas U_r(a,1) with integer a≥4 is nonsquare for r>3, except (a,r)=(338,4). Primary publication, https://www.numdam.org/item/JTNB_1993__5_2_333_0/ (1993). Here a=l²−2≥7 and a=338 would imply l²=340, impossible. This excludes all m≥2.

## Exclude odd indices for odd second base

For i=2m−1≥5, Binet or the adjacent determinant identity gives
 G_{2m−1}+1=U_{2m}+1=(U_m−U_{m−1})(U_{m+1}+U_m).
The positive factors are coprime: modulo A=U_m−U_{m−1}, the second factor is l U_m, gcd(A,U_m)=1, and A≡±1 mod l. If a square, A is a square.

Put γ=(√(l+2)+√(l−2))/2, δ=γ^{−1}; then γδ=1, γ²+δ²=l. Binet shows
 A=(γ^{2m−1}+δ^{2m−1})/(γ+δ).
The roots γ,−δ have sum √(l−2), product −1. Thus A equals the odd normalized Lehmer number U_{2m−1}(√R,Q) with R=l−2, Q=−1, positive discriminant R−4Q=l+2. If l odd, R positive odd. If R is not square, McDaniel, Square Lehmer Numbers, Colloquium Mathematicum 66 (1993), 85–93, Theorem 2, https://matwbn.icm.edu.pl/ksiazki/cm/cm66/cm6619.pdf, has assumptions R,Q coprime odd, R positive nonsquare, Δ>0 (beginning §3); Q≡3 mod4 then only possible square indices ≤4 or 6, excluding 2m−1≥5 odd. If R square, ordinary Lucas P=√R is positive odd and Q=−1; the Ribenboim–McDaniel theorem for relatively prime odd parameters positive discriminant gives square indices only 0,1,2,3,6,12. Primary follow-up Bremner–Tzanakis, Lucas sequences whose 12th or 9th term is a square, J. Number Theory 107 (2004), 215–227, https://users.math.uoc.gr/~tzanakis/Papers/Fibonacci_9_12.pdf, p. 1 explicitly states the theorem; original DOI 10.1006/jnth.1996.0068. These cited deep results, not newly proved here, exclude A square.

The even-base odd-index case remains outside this argument.

## Counting asymptotics

For integer M=floor X≥2, the exact total is 2M−3 + sum_{i≥2} N_i(X), where N_i(X)=#{k≥3:G_i(k)≤X}. This counts multiplicity, not just the union. Each G_i is monic degree i and strictly increasing on integer k≥3 (also from recurrence), so N_i(X)=X^{1/i}+O_i(1): for fixed i, G_i(k)=k^i+O_i(k^{i−1}), bounding its inverse threshold within O_i(1). Uniformly G_i(k)>(k−1)^i for i≥1: G_1=k>k−1 and G_{j+1}>(k−1)G_j because G_j>G_{j−1}. Thus N_i(X)≤X^{1/i} and it vanishes for i>log_2 X. Split the tail at J+1, then bound all i≥J+2 by (log_2 X) X^{1/(J+2)}=O_J(X^{1/(J+1)}). Adds the asserted expansion.

The G_2 and G_3 families are injective and disjoint by the elementary proof. The set of integers represented with some i≥4 has size ≤sum_{i≥4}N_i(X)=O(X^{1/4}). Away from this exception, represented n are exactly the union G_2/G_3 and have |A(n)|=3. Any |A(n)|≥4 requires some i≥4. This yields the two counting statements. Note the broad G_2 collision theorem improves which family can meet G_2 but does not currently improve the global O(X^{1/4}) exceptional bound.

## Novelty and limitations

Primary latest source arXiv:2603.17434v2 credits the orbit recurrence, CRT count, average estimate and first-index disjointness. The new deductions above use these and classical square Lucas/Lehmer results explicitly. Targeted searches for a later resolution found no proof of general Conjecture 3.3; no priority assertion is made. The given structural classes and uniform collision exclusions do not establish global pairwise disjointness, in particular even-base odd-index collisions and collisions between indices ≥3 remain possible mathematically.
