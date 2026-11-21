# Verification record

Staging folder for the note *Truncated Möbius divisor sums on prime reflections at a fixed even centre*. Prepared 26 November 2026. The referee is an AI system (Anthropic Claude). This is not peer review and no human specialist has checked the proofs.

## 1. Scope

The note merges three groups of results from the source records:

- **(A)** The fixed-centre absolute bound and its marked form, the matching dyadic lower bounds, the transfer to the radical cutoff with odd-order vanishing, and the exponential tail. These are Theorems 1.1, 1.3, 1.4 and 1.7, Corollaries 1.2 and 1.6, and Lemma 1.5.
- **(B)** The fractional moments of M_Y over smooth integers (Proposition 1.8).
- **(C)** A rough-reflection variant with exponent δ/2. It is mentioned in Remark 1.10 without proof.

Source documents read in full for this record:

- signed-shell campaign: `RESULTS.md`, `switch/SHARP_ROW_BOUND.md`, `RADICAL.md`, `MATCHING.md`, `factor/FULL_HARD_LOWER.md`, `factor/HARD_EXPONENT_AUDIT.md`, `factor/RADICAL_CUTOFF_AUDIT.md`, `check_identities.py`, `dispersion/check_radical.py`, `dispersion/check_price.py`
- radical-even campaign: `RESULTS.md`, `tail/ORDER_TAIL.md`
- mixed two-large campaign: `MOMENTS.md`, `OPTIMAL.md`, `mobius_prior_art.md`, `REVIEW.md`, `optimal_check.py`
- fixed-centre compensation campaign: `M_TAG.md`, `FEW_FACTORS.md`, `check_m_tag.py`, `check_fold.py`

External statements read directly from the primary sources for this record:

| Input | Source | Statement checked |
|---|---|---|
| Support estimate | Granville–Koukoulopoulos–Maynard (GKM), arXiv:1606.06781v4, eq. (1.4) | #{n ≤ x : M_R(n) ≠ 0} ≍ x (log R)^(−δ) (log log R)^(−3/2) for x ≥ R^(5/2). Proved in GKM §5. |
| Support, weaker form | GKM §1.1 | The lower bound for x ≥ R^(1+ε) is stated as a consequence of "an easy generalization" of Ford's Theorem 4 (footnote 3). It is not proved in the paper. **Not used in the note** (see MINOR-1). |
| Tilted second moment | GKM Theorem 10.1(b) | For k ∈ Z≥1, A ∈ Z≥0 with A ≤ (1/2k)·C(2k,k) − 1 and 1 − 1/C(2k,k) ≤ v ≤ 2 − ε: ∏_{p≤R}(1 − 1/p) Σ_{P⁺(n)≤R} v^Ω(n) M_{f_A}(n;R)^(2k)/n ≪ (log R)^(v·C(2k,k) − 2k(A+1)) (log log R)^(O_k(1)). At k = 1, A = 0: the hypothesis is 0 ≤ 0, the range is 1/2 ≤ v ≤ 2 − ε, the bound is (log R)^(2v−2), and f_0 = 1_(−∞,1], so M_{f_0}(n;R) = M_R(n). Used with v = 1/(2 log 2) = 0.7213. |
| Proposition 5.1 | GKM | For 1 ≤ Y ≤ Z ≤ W ≤ X/(2Z) and 2Z ≤ W ≤ Z²: H(X,Y;Z,W) ≪ (X/log Y) λ^(−δ) (1 + log λ)^(−3/2), with W = Z^(1+1/λ). Checked against its use in (C). |
| Upper-bound sieve | Tao–Teräväinen, arXiv:2109.06291v2 (J. London Math. Soc., doi:10.1112/jlms.12663), Lemma 3.2 | Suppose 0 ≤ ω(p) ≪ 1 for p ≤ x, and E ⊂ {n ≤ x} avoids at least ω(p) classes mod p. Then E_{n≤x} 1_E(n) ≪ ∏_{p≤x}(1 − ω(p)/p). The note uses ω(p) ≤ 2, translated intervals, and ω(p) = 0 above the sifting limit. All three are allowed by the statement. |
| Goldston–Yıldırım | Huang–Li, arXiv:2005.03811v2, Lemma 1, quoting Goldston–Yıldırım, Integers 3 (2003) A5, Lemma 2.1 | For any positive integer N and log N ≪ log R: Σ_{d≤R,(d,N)=1} μ(d)/φ(d) log(R/d) = 𝔖(N) + O(e^(−c√log R)). Their 𝔖(N), equation (2), is 2∏_{p>2}(1 − 1/(p−1)²)∏_{p\|N,p>2}(1 + 1/(p−2)) for even N, the same as the note's. |
| Mean square | de la Bretèche–Dress–Tenenbaum, arXiv:1902.09956v6, (1·5) and Théorème 1.1 | S(x,z) = Σ_{n≤x} M(n,z)² ≪ x for all x, z ≥ 1. Used only in (C). |
| Bombieri–Vinogradov, zeta bounds, PNT | Davenport ch. 28; Montgomery–Vaughan §6.1 | Standard. |

## 2. Verdicts

| Result | Verdict |
|---|---|
| (A) Theorem 1.1 and Corollary 1.2 (sharp row bound, explicit exponent) | **Correct.** I re-derived the whole proof. The note's version adds a tag s with factor 1/φ(s) and E₁ ∈ {0} ∪ [N^0.3, E₂], so that the marked, unmarked and cumulative forms come from one statement. The margins were rechecked for this wider range. |
| (A) Theorem 1.3 (dyadic sign populations) | **Correct.** Every size comparison in the row evaluation was rechecked. The tuple-to-(N,p) map is injective even without the tag, so the unmarked form is proved directly. |
| (A) Theorem 1.4, Lemma 1.5, Corollary 1.6 (radical cutoff, odd-order vanishing) | **Correct.** |
| (A) Theorem 1.7 (exponential tail) | **Correct** at the level of detail checked: all inequalities and parameter constraints, and the adaptive-scale bookkeeping. The constants are astronomically large. |
| (B) Proposition 1.8 | **Correct after one repair** (MINOR-1). It is a direct corollary of GKM (1.4) and Theorem 10.1(b), and the note says so. |
| (C) The δ/2 variant (M_TAG.md (1)) | **No error found** in the support lemma (2). Its use of GKM Proposition 5.1 meets every hypothesis (Y = q ≤ Z = R/q, 2Z ≤ W = R ≤ Z², W ≤ X/(2Z) from S ≥ 3R^2.01 and q^j ≤ R^0.01), and BDT (1·5) gives the mean square. The main argument (prime-tag cells, two-form sieve, dyadic sum) was read and no error was found, but it was not re-derived line by line. **Not included as a result.** Its sum has a different shape (weight log m/log n, divisor window on m, bounded F on rough support) and a weaker exponent. FEW_FACTORS.md is a separate result and is excluded. |

**No FATAL issue was found. Nothing in the note is presented as proved unless it was checked as above.**

### Exponent algebra (checked by hand and by `checks/exponents.py`)

- Put α = 1/log 2. Then δ = 1 − α(1 − log α), since log α = −log log 2. Interval: 0.0860713320559….
- Theorem 1.1 uses h = 2 log 2 and λ = 2α log α − 1 = 0.05753…, which lies in (0,1). Then h·2^λ = 2 log 2 · α²/2 = α, and 2/h = α. The Cauchy–Schwarz exponent is (1 − λ + 2α)/2 = 1 + α − α log α = 2 − δ. The conditions used are q = α > λ (for convergence of the least-prime series) and 2/h = α > 1 (for integrability at 0).
- Theorem 1.1 has exponent V^(−2) · V^(2−δ) = V^(−δ) with V = L/(log L)², which gives L^(−δ)(log L)^(2δ). The a = 1 terms cost L/V² = (log L)^4/L, which is smaller.
- Proposition 1.8: v = α/2 ∈ [1/2, 1), u = α < 2 and K₀ = α log log Y. Both Hölder brackets equal α − α log α = 1 − δ. The multiplier v^(β/2) u^(1−β/2) = α 2^(−β/2) is at least 1 exactly when β ≤ β* = 2 log α/log 2 = 1.0575327458….
- Theorem 1.7: θ = (1 + 2√2 z)/2 < 2 if and only if z < 3/(2√2) = 1.0607. For z = 1.005, 10 log z = 0.0499 < δ and 2ez = 5.46 < 8.

### Uniformity in N

All implied constants in Theorems 1.1–1.4 are absolute, or depend only on the fixed C. The inputs used are absolute too: the sieve with at most two classes per prime, Bombieri–Vinogradov, the Goldston–Yıldırım lemma, and the zeta bounds. N enters only through N/φ(N) ≪ 𝔖(N) and the discarded set p | N. Theorem 1.3 is a dyadic average and makes no claim at individual N. Theorem 1.7 depends on z (and on C in part (1)).

## 3. Issues (numbered)

**FATAL:** none.

**SERIOUS:** none outstanding.

**MINOR** (each fixed in the note unless stated otherwise):

1. **(B) Lower bound used an unproved range.** MOMENTS.md integrates the GKM support bound from Y^(6/5), relying on the x ≥ R^(1+ε) form in GKM §1.1. GKM give that form only as a consequence of "an easy generalization" of Ford's theorem. What GKM prove is (1.4), for x ≥ R^(5/2). *Fix:* integrate over [Y^(5/2), Y³] and remove the Y-rough cofactor using M_Y(bm) = M_Y(b) and an upper sieve (paper §7). The statement is unchanged.
2. **The range of GKM (1.4) is quoted inconsistently in the sources** (R⁴ in MATCHING.md, R^(5/2) in HARD_EXPONENT_AUDIT.md, R^(1+ε) in MOMENTS.md). The correct range is x ≥ R^(5/2). The lower-bound construction uses u ≥ X^0.0013 ≥ R^7.2, so it is unaffected.
3. **Cutoff range.** SHARP_ROW_BOUND.md states its margins for cutoffs in [N^0.40, N^0.51]. With the tag s and E₁ = u/s, the note needs E₁ ≥ N^0.3. The margins were rechecked:
   - breakpoint gaps ≥ N^0.28;
   - complementary variable ≥ N^0.39;
   - divisor-expansion intervals ≥ N^0.18.

   Lemmas 3.1–3.3 are stated with these margins.
4. **"o(1)" made explicit.** The sources write L^(1−δ+o(1)). The note proves L^(−δ)(log L)^(2δ) for the unmarked sum, L^(1−δ)(log L)^(1+2δ) for the marked sum, and L^(−δ)(log L)^(1+2δ) for the radical error.
5. **Interval partition in the edge estimate.** The source's subdivision argument was informal about short end pieces. The note's Lemma 3.1 uses dyadic pieces with the last piece of ratio in (2,4]. Every piece then has length at least N^0.28.
6. **Reciprocal-zeta citation.** The sources cite Trudgian (Funct. Approx. 2015) for 1/ζ(1+1/V+iτ) ≪ log(2+|τ|). That bound is classical, and the note cites Montgomery–Vaughan §6.1 instead.
7. **Prime-power b in the lower bound.** MATCHING.md says prime powers contribute O(L log L). The right figure is O(L): the integral is log q ≤ L and Σ q^(−j) over the range is O(1). Harmless either way.
8. **Framing.** The source headlines ("Consequence for Goldbach") could be read as progress on Goldbach. The note states that Corollary 1.6 is an identity, that it needs an unproved uniform bound E_even ≤ (1 − ε)𝔐, and that the numerics give E_even ≈ 𝔐/2. *Not a mathematical error.*
9. **Novelty of (B).** The source tracker calls B "remark-level". The note presents it as a direct corollary of GKM, which is accurate.
10. **Unchecked forward citations.** The prior-art audit (mobius_prior_art.md) relied on thin forward-citation indices, and Indlekofer–Timofeev was not re-checked here. Priority is not claimed. *Not fixed; disclosed.*

## 4. Excluded material

Side results in the source records are not used in any proof in the note, so they are excluded:

- signed-shell campaign: `switch/CENTERED.md`, `switch/ROW_LOWER.md`, `FIVE_SMOOTH.md`, `factor/THREE_PRIMES.md`, `factor/FULL_SELECTOR.md`, `dispersion/ROUGH_PARTNERS.md`, `dispersion/DENSE_SHELL.md`, `dispersion/RADICAL_AUDIT.md`, `dispersion/check_price.py`, `dispersion/check_parameters.py`
- radical-even campaign: everything except `RESULTS.md` (for orientation) and `tail/ORDER_TAIL.md`. This excludes `tail/ORDER_TAIL.md` §§4–5 (sextic geometry, small-prime faces).
- mixed two-large campaign: the fixed-centre transfer at the end of `MOMENTS.md` and `OPTIMAL.md` §"Transfer to the prescribed centre". These depend on the switching bound in `GLOBAL.md`, which was not refereed.
- fixed-centre compensation campaign: `FEW_FACTORS.md`, `check_m_tag.py`, `check_fold.py`
- campaigns listed by the tracker as related side results (balanced-sextic, second-cofactor, unpaid-excess, prime-share, least-triple): not needed and not read.

## 5. Replay in staging

Environment: macOS, Python 3.10.14, TeX Live 2026 (`latexmk` at /Library/TeX/texbin). All commands were run from this folder.

### Checkers

```sh
cd checks
python3 -I -B check_identities.py    > outputs/check_identities.txt   # exit 0, ~1.4 s
python3 -I -B check_radical.py       > outputs/check_radical.txt      # exit 0, <1 s
python3 -I -B optimal_check.py       > outputs/optimal_check.txt      # exit 0, <1 s
python3 -I -B exponents.py           > outputs/exponents.txt          # exit 0, <1 s
python3 -I -B shell_identities.py    > outputs/shell_identities.txt   # exit 0, ~11 s
python3 -I -B illustrate.py          > outputs/illustrate.txt         # exit 0, ~3 s
```

Outputs:

```
check_identities: 19999 integer radicals, 219626 tag/cutoff identities, 2234 quartic rows, 165 sharp-box realizations
  Sextic examples by sign: {1: (3, 5, 7, 11, 13, 17), -1: (3, 5, 7, 11, 13, 199), 0: (3, 5, 17, 23, 199, 5003)}
  All 32 five-factor subset weights checked.
check_radical: Verified parity and quartic kernels on 791 integer log vectors.
optimal_check: Both moment inequalities passed. Rational intervals certify delta and beta to nine decimal places.
exponents: delta, lambda, q = 2/h, beta_* enclosed; Cauchy-Schwarz exponent equals 2 - delta to within 3.1e-40;
  z = 1.005: 8z^2 < 9, 10 log z = 0.049875 < delta, 2ez < 8. All exponent enclosures passed.
shell_identities: (1) 213300  (2) 3000  (3) 33750  (4) 35991  (5) 4998 cases passed
illustrate:
 N         A/M      K/M      (G/2)/M  Eodd3
 100000      0.2481   1.0505   0.5003  1.0e-11
 262144      0.3075   1.0429   0.4930  3.1e-11
 1000000     0.2314   1.0288   0.4989  1.3e-10
 2097152     0.2974   1.0108   0.4915  2.9e-10
```

(Eodd3 is a floating-point sum of terms that are exactly zero, so the printed values are rounding error.)

Checker provenance (SHA-256):

| File | Source SHA-256 | Shipped |
|---|---|---|
| `check_identities.py` | 0d94cb38…5b64d | identical |
| `check_radical.py` | 253b71f5…e1e27 | identical |
| `optimal_check.py` | cf4badeb…b7c01 | modified: the line `from switch_check import lg` is replaced by verbatim copies of `small_log` and `lg` from the source `switch_check.py` (5f87425f…7bb15), so that the file runs under `python3 -I` |
| `exponents.py`, `shell_identities.py`, `illustrate.py` | — | new for this folder |

`check_price.py` (signed-shell campaign), `check_m_tag.py` and `check_fold.py` (fixed-centre compensation campaign) support excluded results and are not shipped.

What the checkers do **not** do: they test finite instances of identities and rational enclosures of constants. They test no asymptotic inequality and no sieve or Fourier estimate.

### Paper

```sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error signed_mobius_reflections.tex
```

Exit 0, 14 pages. The log has no warnings, no overfull or underfull boxes, and no undefined references. The build artefacts (`.aux`, `.log`, `.fls`, `.fdb_latexmk`, `.out`) were removed after the build. The bibliography contains only works whose bibliographic data was taken from the primary sources (GKM's reference list, the Huang–Li reference list, the arXiv records) or from standard books. No page numbers were added that were not in those records. Where only an arXiv number was available, only that is given.

### Hygiene

Recursive greps of this folder (including the PDF) for the local home-directory prefix and for the local user name, as required by the staging standard, return no matches. There are no email addresses, no third-party PDFs and no copied documentation. `SHA256SUMS` covers every file except itself and was generated last with `shasum -a 256`.

## 6. Not done

- No human or specialist review.
- No Lean formalization.
- No independent re-derivation of Ford's or GKM's theorems; they are used as published.
- The research-handoff registry was not updated, because this task was restricted to writing inside this folder.

## Bibliography check (26 Nov)

All 12 entries checked. Sources: arXiv API and abstract pages, Crossref (`api.crossref.org`), zbMATH Open API, publisher tables of contents, author-hosted PDFs. Recompiled with `latexmk -pdf -interaction=nonstopmode` (no errors, no undefined references or citations); auxiliary files removed; `SHA256SUMS` regenerated and checked with `shasum -a 256 -c`.

Corrections:
- de la Bretèche–Dress–Tenenbaum: published, Mathematika 66 (2020), 416--421.
- Granville–Koukoulopoulos–Maynard: published, Ann. Sci. Éc. Norm. Supér. (4) 54 (2021), 1089--1177. The note "numbering as in this version" (arXiv v4) was added.
- Huang–Li: published in *Combinatorial and Additive Number Theory IV*, Springer Proc. Math. Stat., 2021, 323--346.
- Koukoulopoulos: published, IMRN 2010, no. 24, 4585--4627.
- Tao–Teräväinen: volume and pages added, J. London Math. Soc. (2) 106 (2022), 3317--3378.

Confirmed unchanged: Davenport, Dress–Iwaniec–Tenenbaum, Erdős–Hall, Ford 2008, Goldston–Yıldırım (Integers 3, A5), Hall–Tenenbaum, and Montgomery–Vaughan.
In-text locators confirmed: [GKM, (1.4)], [GKM, Proposition 5.1] and [GKM, Theorem 10.1(b)] (arXiv v4); [TT, Lemma 3.2] (sieve upper bound); [HL, Lemma 1] (= [GY03, Lemma 2.1], as HL state); [Dav, Ch. 28] (Bombieri's theorem); [MV, §6.1] ("A zero-free region", CUP table of contents).

Unverified fields: none.

PDF `paper/signed_mobius_reflections.pdf` SHA-256: `91e58148abb0d4d9bc9ebfedf14b0a676b092e50e834e3177205d6662fed8520`.
