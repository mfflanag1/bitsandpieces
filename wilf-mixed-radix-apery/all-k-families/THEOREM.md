# Follow-up: explicit mixed-radix Wilf families in every fixed dimension

Separate addendum to the frozen mixed-radix criterion, not a new approval candidate. Use Chatterjee–Mandal–Mohan arXiv:2612.02495v1 Theorem 1.4 as in preceding proof. The source's original result and conjectural status remain unchanged.

Fix integer k≥2. Define A=k(k+1)/4 and C=ceil((A+1)^2). Choose integer t≥4 satisfying t^(2k−2)≥4C. Put ρ=t^k, m=C t^(2k+2), d=m/ρ=C t^(k+2). For j=1..k take low generator b_j=j m+m/t^j. These are integers and strictly increasing in j. In Z/mZ, H_j=<b_1,...,b_j> has order t^j (each residue equals m/t^j and preceding subgroup contained therein). Hence b_j has relative order t mod H_(j−1), and no b_j is reducible using smaller generators, since its residue is outside H_(j−1). Add d−k−1 generators m²+r for distinct residues r∈{1,...,m−1}\H_k, including residue 1. This is possible since d≥ρ>k+1 and m−ρ≥d−k−1. All high generators larger than b_k (m>k+1); none reducible by only low generators as residue outside H_k, or by another high generator plus a positive element since differences <m. gcd=1 since m²+1 included. Thus numerical semigroup with exact minimal generators d and multiplicity m, f1=floor(b1/m)=1.

Take k-dimensional residue box with each radix t, product R=ρ. Mixed radix criterion gives
 Φ≤ ρ(t−1)/2 ∑_{j=1}^k (j+t^(−j))
 ≤ ρ[(t−1)A+1/2],
since (t−1)∑_{j=1}^k t^(−j)=1−t^(−k)<1.
Thus choose y=ρ−1+ceil((upper bound)+ρ−1)≤ρ[(t−1)A+2.5]≤ρt(A+1) because 2.5≤A+t. Then binom(y,2)+1≤(A+1)^2 t^(2k+2)/2+1≤C t^(2k+2)/2+1, while m−d≥15 C t^(2k+2)/16 since ρ≥16. This proves Wilf on this infinite family. For each fixed k, m=Cρ^(2+2/k), so every exponent of the earlier conditional hierarchy is explicitly instantiated.

Comparison with the source's displayed criteria: a2 absolute order t<ρ excludes Cor1.7 and coprimality/prime-divisor alternatives of Theorem 1.3 (m has prime divisors ≤t<ρ, since t|m). Any eligible element u with order≥ρ must have u≥b_k, because all elements less than b_k are generated from m,b1,...,b_(k−1). Hence β=floor(u/m)≥k≥2. Cor1.10 requires y≥ρ−1+ceil(3ρ(ρ−1)/2)≥ρ², and m−d<Cρ²t²≤ρ⁴/4 by t^(2k−2)≥4C, less than binom(ρ²,2)+1. Cor1.12 has aρ≥m²+1 because ρ>k+1, so generator quotient≥m and y≥ρ−1+(ρ−1)(m+1), plainly outside allowed count since ρ≥16. No blanket novelty over all Wilf criteria.

Exact symbolic check below evaluates representative k=2..12, t minimal satisfying the explicit constraints, comparing integer-scaled inequalities without constructing the large generator lists. This is corroboration only; the analytic estimates cover every fixed k and every admissible t.
