# Verification record

Staging replay and referee reading, 26 November 2026. All review is by AI systems (an earlier Codex review; this Claude referee reading). No human specialist has read the proof.

## 1. Referee report on the written proof

**Scope.** The analytic proof as written in the four campaign notes (theorem with five steps; direct lower bound; loss measure; switching audit), and the paper `paper/fixed_centre_u_plus_qr.tex` that replaces them in this folder. The parity-limit note and the excluded 896/249 addendum (Lichtman moving-residue input) were not refereed. The paper mentions the parity remark only as a limitation.

**Verdict: SOUND.** No FATAL or SERIOUS issue. The nine MINOR issues below are presentational or concern unused cases. All are resolved in the paper. None changes a constant or a hypothesis.

### Checks performed

1. **BFI Theorem 0(b), direct use.** The text was checked against the 1986 paper (§1 hypotheses (A1), (A2); §2 Theorem 0 and its proof). The statement is Σ_{c≤x^{1/2}(log x)^{-B}} max_{(a,c)=1} |Δ_{α*β}(c;a)| ≪ ‖α‖‖β‖x^{1/2}(log x)^{-A}. The maximum over residues is inside the sum over moduli. No condition is placed on α, and the implied constant depends only on A, B₀ and ε. In the direct use α = 1_{primes in [5X/4,3X/2]} and β = 1_{primes in [2Y/5,Y/2]}, with θ = 1−κ ∈ [133/200, 2/3]. Condition (A2) holds by Siegel–Walfisz for k ≤ (log)^C and by the trivial bound N₁/k + 1 otherwise. The condition (n,d)=1 removes ≤ ω(d) ≤ τ(d) primes. The residue is a = N, and only moduli m with (m,N)=1 are needed: g(ℓ)=0 for ℓ | N, and 𝒜_m = 0 when (m,N) > 1 after the O(X+Y) pairs with q | N or r | N are removed. The principal-mass replacement costs ≪ X+Y.
2. **Local factor.** V(z) = ∏_{ℓ<z, ℓ∤N}(1−1/(ℓ−1)) = (1+o(1))𝔖(N)e^{−γ}/log z. This was rederived prime by prime, including the factor 2 at ℓ=2 and (ℓ−1)/(ℓ−2) at odd ℓ | N. It matches the stated convention for 𝔖(N).
3. **Direct sieve.** We checked the following.
   - The identity Σ W = S(𝒜,z) − Σ_e w(e) S(𝒜_e,z) holds for every n.
   - Positive weights use the upper sieve and negative weights the lower sieve.
   - For d | P(z), (𝒜_e)_d = 𝒜_{ed}, and m = ed determines e as the z-rough part of m. So the remainders sum to ≤ Σ_{m≤D}|r_m|.
   - Every table tuple has right endpoints summing to ≤ d − 19/800, so each residual level is ≥ N^{19/800}/L^B and the sieve o(1) is uniform.
   - For s' < 1, which does occur (s' ≥ 19/32), the bound F(s) = 2e^γ/s is justified by sifting at the square root of the residual level.
   - The normalisation 25e^{−γ}G(s) = 4Ḡ(s)/(1 − t/d) at s = (d−t)/a was rederived, as were the measures dx/x by partial summation, the 1/∏c_j! symmetry, and the o(1) cost of coincident primes and of e with (e,N) > 1.
   - Non-squarefree sifted rows contribute O(N/z).
4. **W ≤ 1 on good rows.** For u = p₁p₂ with p₁ < p₂, the larger factor exceeds √(N/4), which is in the unmarked range. So W = 1 − w(bin p₁), and all singleton weights are ≥ 0 (verifier assertion).
5. **Switching.** We checked the following.
   - Each modulus c = qd satisfies c ≤ (3/2)X·D_r < N^{1/2}L^{−b}, and c determines q because two markers have product > N^{2/3}.
   - Since d < D_r < q, (q,d) = 1, and (qd, N) = 1.
   - The condition d | (N−u)/q is equivalent to u ≡ N (mod qd).
   - In each box, β is one prime coordinate and α is the convolution of the other prime coordinates. Hypothesis (A1) holds with ε = 1/26 because every coordinate lies in [N^{1/25}, N^{24/25}]. Hypothesis (A2) is only needed for β.
   - The principal coprime mass is replaced by the full box mass Z at cost ≪ Z·L/z. This is legitimate in absolute value with bounded sieve coefficients.
   - The upper sieve at s = 2 gives 𝔖(N)Z/((q−1)log z_r) with log z_r ∼ (1/2 − κ)L/2.
   - Summing over q gives C_κ = 2(1−κ)/(1/2−κ). This is 8 at κ = 1/3 and 532/66 at κ = 67/200. In units 4H it is 2 and 133/66 respectively.
6. **Density integral.** The (1/k!) simplex measure follows from PNT for the last prime on intervals that are fixed multiples of N/P (P ≥ N^{1/25}·…), then partial summation. Bin faces have zero measure. The 2! cancellation for the k = 2 strip gives ∫_{.04}^{.041} dx/(x(1−x)) ≤ .001/(.04·.96).
7. **Combination.** Write 𝒢 for the good rows, 𝒮 for the strip and ℬ for the rows with Ω ≥ 3. Then |𝒢| ≥ Σ_𝒢 W ≥ ΣW − Σ_ℬ W₊ − Σ_𝒮 W. On 𝒮, W = 1 − w(0) = 0.16705, because the strip lies in bin 0 = [0.04, 0.06875) and the cofactor is unmarked. The margin in units 4H is K₀ − 2I − 2J₀ = 3649460209/(1.5·10¹²). Since 4H ∼ (9/20)𝔖N/L³, the final coefficient is 10948380627/10¹³ > 10⁻³. This was checked in exact rationals.
8. **Order of limits.** N → ∞, then the box ratio ξ → 0, then the face width η → 0. This is legitimate because the margin is a fixed positive number. The integer certificates enter only as the two numbers K₀^lo and I^hi.
9. **Corollaries.** The q-ranges [5X_i/4, 3X_i/2] with X_i = 2^i N^{1/3} are disjoint, and there are L/(600 log 2) of them up to N^{67/200}. For κ ≤ 67/200 the margin exceeds 0.0011 in units 4H. In every row q is the smaller prime factor of N−u, so no u is counted twice. For prime-disjointness, the maximal prime degree is ≪ N^{0.959}/L, which comes from the u-factors.

### Issues (all MINOR)

| # | Location (source note) | Issue | Resolution in paper |
|---|---|---|---|
| 1 | direct note vs loss note | Bin 15 is [377/800, 1/2) in one note and [377/800, 1] in the other. | Immaterial: neither checker allows a table entry in bin 15 (`direct_check` asserts Σ(55+23b) < 400, `loss_check` asserts b ≤ 14). The paper uses one convention: marked bins 0–14 and an unmarked range [377/800, 1]. |
| 2 | theorem step 3 | The two-factor strip uses the switched bound with k = 2, but the switching audit writes out only k ≥ 3. | Proposition 5.1 is stated and proved for 2 ≤ k ≤ 24. Hypothesis (A1) holds for k = 2 because both factors lie in [N^{1/25}, N^{24/25}]. |
| 3 | switching audit | Short intervals at bin boundaries are handled by a difference of two prime sequences β₁ − β₀. This is valid but unnecessary. | The paper partitions [z, N] into intervals of ratio in [1+ξ/2, 1+ξ] that refine all breakpoints, so every β has length ≫_ξ its scale. |
| 4 | theorem step 4, switching audit | Uniformity of the o(1) over O(L) marker ranges is asserted by compactness. | Propositions 4.1 and 5.1 are stated uniformly for κ ∈ [1/3, 67/200], and the paper names the uniform inputs. BFI's constant depends only on ε, A and B₀. |
| 5 | theorem | The "rough Chen milestone" is not defined. | Replaced by an explicit sentence: if no u is prime, the selected representations are N = p₁p₂ + qr. |
| 6 | theorem, direct, switching notes | Three normalisations are used: H with the length |K| and log Y, and 𝒰 with the count of prime pairs. They agree asymptotically. | One H = 𝔖|𝒬||ℛ|/L throughout. |
| 7 | switching audit, last section | The 17/50, 33/4, 0.005𝒰 and 10⁻⁶ figures predate the N^{41/1000} strip. | They are consistent but superseded. The paper uses 67/200 and 133/66, as in the theorem note. |
| 8 | direct note | "At most three possible q" is a loose but true bound. Given u, the representation N − u = qr is unique. | Stated as unique in the paper. |
| 9 | all | The o(1) is ineffective (Siegel–Walfisz), and this is only stated implicitly in places. | Stated in the theorem remark, abstract and README. |

No fixes were needed in the frozen verifiers. The source notes themselves were not modified, because they are read-only.

## 2. Replay of the frozen certificate

The archive `fixed-centre-certificate.zip` has SHA-256 `0b820c95baf077ce96a9e3ea3786f8317d3cb541d6df2fbe36dbd1f488bf0c5f`, which matches the recorded value. It was extracted with `python3 -I -B -m zipfile -e` into a fresh directory, and `shasum -a 256 -c SHA256SUMS` reported all 10 entries OK. The four shipped files are byte-identical to the archive copies (`cmp`):

```
0dd41ee624f0d66fe09851d892c03cd882368dddcbd3f29930adca3f04d702f1  frozen/direct_check.py
1903882f47ee956a48f771a1d6cdeeda036539b5132e5f32d7d8cfc4a0463be3  frozen/loss_check.py
d822f6df0f41e7508295490119c796840cc2b0821cb9ed5d157fec8047745427  frozen/consequences_check.py
81b77e847a1018707b9c2c649266f26086a28f0d4b4408b1424db1be2711c0d4  frozen/weights.txt
```

The replay ran on Python 3.10.14 from `checks/`. Outputs are in `checks/out/`, and all three runs exited 0.

```
$ python3 -I -B frozen/direct_check.py
Base numerator bounds 3509031817641 3509211731459
Direct numerator bounds 169436740306 175340168998 denominator 1000000000000

$ python3 -I -B frozen/loss_check.py
Certified switched loss <= 79151623/1000000000
Coarse multisets 30668; positive, possibly contributing multisets 8905
By factor count, 3 through 25: [68381544, 1692, 2680225, 2052011, 5327239, 141458, 301623, 176762, 71456, 15895, 1589, 93, 8, 6, 5, 5, 4, 3, 2, 1, 1, 1, 0]

$ python3 -I -B frozen/consequences_check.py
Baseline margin, strip charge, final count coefficient 5566747153/500000000000 3341/384000 10948380627/10000000000000
Semiprime mass > 1.3685; break-even upper coefficient < 0.513
Centre, prime rows, semiprime rows, greedy disjoint count 65536 7 12 2
Centre, prime rows, semiprime rows, greedy disjoint count 1000000 81 203 5
```

Confirmed values:
- K₀ ∈ [0.169436740306, 0.175340168998]
- I ≤ 0.079151623
- Strip charge 3341/384000
- Final coefficient **10948380627/10¹³** > 10⁻³

## 3. Independent engine

The engine in `checks/independent/` was written on 25 November 2026 from the written definitions only. It uses exact piecewise-polynomial densities and Taylor models of F̄ and f̄ in `mpmath.iv`, at 160 bits with outward rounding. It needs `mpmath` (1.3.0 was used). The staging copies differ from the originals only in two path edits: a docstring in `m2_engine.py`, and the `sys.path` line in `m2_selftest_breakpoints.py`, which is now relative to the script's own directory.

```
$ python3 -I -B independent/m2_k0.py frozen/weights.txt out/m2_k0.json
K0 in [0.172388567731279972248152, 0.172388567734613181713954]      (inside [0.169436740306, 0.175340168998])

$ python3 -I -B independent/m2_loss.py frozen/weights.txt out/m2_loss.json            # tol 1e-9
I in [0.078109845350391614, 0.078109845449278163]
$ python3 -I -B independent/m2_loss.py frozen/weights.txt out/m2_loss_tol12.json 12   # tol 1e-12
I in [0.078109845362945893, 0.078109845363038151]                   (below 0.079151623)
```

Both runs visit 30,668 multisets, of which 8,905 are positive and contributing, matching the frozen checker. The tol-12 interval reproduces the 25 November record exactly.

Self-test, `python3 -I -B independent/m2_selftest_breakpoints.py frozen/weights.txt`: 21 PASS, 0 FAIL, `ALL SELF-TESTS PASSED`, exit 0 (35 min wall time on a shared machine; output in `checks/out/selftest_breakpoints.txt`). T4 compares against mpmath quadrature with breakpoints at the kinks s ∈ ℤ/32. This comparison is a float sanity check and is not part of the certificate.

## 4. Paper

`cd paper && latexmk -pdf fixed_centre_u_plus_qr.tex` with TeX Live 2026. The log has no errors, warnings, overfull boxes or undefined references, and the output is 9 pages.

## 5. Hygiene

Recursive greps for local absolute home-directory paths and for the local account name return nothing (also checked in the PDF strings). No email addresses or third-party PDFs are present. `SHA256SUMS` covers every file except itself and was generated last with `shasum -a 256`.

## Bibliography check (26 Nov)

All 10 entries checked. Sources: arXiv API and abstract pages, Crossref (`api.crossref.org`), zbMATH Open API, publisher tables of contents, author-hosted PDFs. Recompiled with `latexmk -pdf -interaction=nonstopmode` (no errors, no undefined references or citations); auxiliary files removed; `SHA256SUMS` regenerated and checked with `shasum -a 256 -c`.

Corrections:
- Togashi–Uchiyama: issue "no. 1--2" could not be confirmed and was removed (`% unverified` comment). Volume, year and pages were confirmed (zbMATH 0131.28804).
- Wu 2008: issue and pages added, no. 4, 367--387 (Crossref).
- Matomäki–Zuniga Alterman: issue no. 2 added.

Confirmed unchanged: Bombieri–Friedlander–Iwaniec, Chen 1973 (zbMATH 0319.10056), *Opera de Cribro*, Halberstam–Richert, Iwaniec, "Rosser's sieve", Acta Arith. 36 (1980), 171--202, Jurkat–Richert 1965, and Walfisz, Math. Z. 40, 592--607. Crossref and the publisher date the Walfisz issue 1936; zbMATH/JFM give 1935. 1936 was kept.
In-text locators: [HR, Ch. 8] is "The linear sieve" (published chapter list). Chen, Iwaniec, Jurkat–Richert and Walfisz are cited without locators.

Changed: `[FI, Ch. 11]` → `[FI, Chs. 11--12]`. Citing papers (arXiv:2209.08949, 2501.16723; Algebra Number Theory 19 (2025)) place the β-sieve in Ch. 11 and the linear sieve (β = 2) in Ch. 12. The book's own table of contents was not accessible.

BFI Theorem 0(b): confirmed (see the follow-up below; also §1 of this file, where hypotheses (A1), (A2) are read in §1 of the paper and Theorem 0 at the start of §2).

PDF `paper/fixed_centre_u_plus_qr.pdf` SHA-256: `ece5d4dcb60759a77a956a17583693b800ab6fb85a6a177fc538f6357047d6f8`.

### Follow-up (26 Nov): BFI Theorem 0(b) confirmed

Theorem 0(b) of Bombieri–Friedlander–Iwaniec (Acta Math. 156 (1986)), at the start of §2, was read in a scan of the published article. Under (A1) and (A2), Σ_{q≤Q} max_{(a,q)=1} |Δ_{α*β}(x; q, a)| ≪ ‖α‖‖β‖ x^{1/2}(log x)^{−A} for Q ≤ x^{1/2}(log x)^{−B₁}. This is the form used here, so the "unverified" entry above is superseded.
