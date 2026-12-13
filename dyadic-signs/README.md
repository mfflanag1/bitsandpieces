# Completely multiplicative signs with reflection symmetry at powers of two

**Maxwell Flanagan · 13 December 2026 · Preprint 1**

[Read the paper (PDF)](paper/dyadic_signs.pdf) · [LaTeX source](paper/dyadic_signs.tex) · [Lean files](lean/) · [Verification record](VERIFICATION.md)

A *sign* is a completely multiplicative function h on the positive odd integers with values ±1. It is *admissible at 2^k* if h(v) = h(2^k − v) for every odd 0 < v < 2^k. It is *hostile at 2^k* if g(v)g(2^k − v) = −1 for every odd 0 < v < 2^k; g is hostile exactly when h = gχ₋₄ is admissible. The signs 1 and χ₈ are admissible at every 2^k with k ≥ 3.

**Main result.** These two are the only signs that are admissible on a set of exponents of positive upper density. Equivalently, χ₋₄ and χ₋₈ are the only signs that are hostile on such a set.

**Scope.** This is a classification of signs. It makes no claim about the Goldbach conjecture. The Lean libraries are called `GoldbachFormal` and `GoldbachReview`; these are library names only, and no declaration in them states or proves anything about that conjecture. The manuscript mentions the binary Goldbach problem as background for the sums it studies and in one conditional remark after Theorem 1.6.

## Results

Numbers are those of the manuscript `paper/dyadic_signs.pdf`.

- **Classification (Corollary 1.4).** A sign is admissible at 2^k for a set of k of positive upper density if and only if h ∈ {1, χ₈}. Equivalently, a sign is hostile on a set of k of positive upper density if and only if g ∈ {χ₋₄, χ₋₈}.
- **One prime (Theorem 1.2).** For each prime p ≥ 11, the exponents k ≤ K at which some admissible h has h(p) ≠ h(p − 8) number at most K(log K)^(−σ_p + o(1)), where σ_p > 0 is an explicit constant. In particular they have natural density zero.
- **Fixed cutoff (Theorem 1.3).** For each fixed P, at a set of k of natural density one, every admissible sign agrees with 1 or χ₈ at every odd prime q ≤ P. The exceptional set does not depend on h.
- **Finite forcing (Theorem 1.6).** If k − 2 has a divisor in [6, 2048], for instance if 8 ≤ k ≤ 2050, then every admissible sign at 2^k agrees with 1 or χ₈ at every odd prime p ≤ 83. These k have natural density 1 − (137/60)∏_{ℓ≤2048}(1 − 1/ℓ) = 0.8322…

**Formal and written.** Lean certifies the classification, the density-zero forms of Theorems 1.2 and 1.3, and Theorem 1.6. The quantitative rate K(log K)^(−σ_p + o(1)) with the explicit exponent σ_p is proved in the manuscript only. For Theorem 1.2 Lean proves a bound C·K·(log K)^(−c) with a positive c that is not computed and is not shown to equal σ_p. The table below gives the details.

## Status

| Category | Statement | Where |
|---|---|---|
| **Lean-certified** | Classification, admissible form: positive upper density iff h ∈ {1, χ₈} | `DyadicSign.PrimeRotation.classification`, `DyadicSign.Review.classification_unfolded`, `DyadicSign.Review.fitsModel_iff`, `DyadicSign.Review.not_density_zero_iff_limsup_pos` |
| **Lean-certified** | Classification, hostile form: positive upper density iff g ∈ {χ₋₄, χ₋₈} | `DyadicSign.Review.hostile_classification` |
| **Lean-certified** | Theorems 1.2 and 1.3 in qualitative form (density zero of exceptional exponents) | `DyadicSign.Review.badRelation_density_zero`, `DyadicSign.Review.badCutoff_density_zero` |
| **Lean-certified** | A logarithmic rate for Theorem 1.2: for each prime p ≥ 11 there are c > 0 and C with #{k < K : some admissible h has h(p) ≠ h(p − 8)} ≤ C·K·(log K)^(−c). The exponent c is the share of the Lean seed set among the primes. It is not computed, and it is not shown to equal σ_p, so this is weaker than Theorem 1.2. | `DyadicSign.Review.badRelation_rate` |
| **Lean-certified** | Theorem 1.6: forcing for p ≤ 83 and 8 ≤ k ≤ 2050 (and whenever k − 2 has a divisor in [6, 2048]), and the density of such k | `DyadicSign.forced_range`, `DyadicSign.forced_of_dvd`, `DyadicSign.forcing_and_density`, `DyadicSign.density_decimal` |
| **Lean-certified** | Vinogradov's theorem, qualitative: for irrational α the mean of e(αp) over primes p < N tends to 0. **This is a formal proof of a classical theorem (Vinogradov 1940), not a new result.** | `DyadicSign.PrimeRotation.primeCancellation` |
| **Lean-certified** | Equidistribution of {θℓ + β} over primes ℓ ≡ 1 (mod 4) in intervals (Lemma 5.2 with a = 1) | `DyadicSign.Review.primeIntervalDistribution` |
| **Lean-certified** | Transport (Lemma 2.1), the base relations (Corollary 2.2), the induction over primes (Lemma 2.3), the two-split algebra for D = p(p − 8) (Lemma 3.1 for that D), two explicit seeds | `transport_row`, `uniform_core`, `classification_of_relations`, `two_row`, `seed13_k63`, `seed11_k979` (namespace `DyadicSign`) |
| Written proof only | The rate K(log K)^(−σ_p + o(1)) in Theorems 1.2, 1.3 and Corollary 1.4, and the constants κ_p, σ_p. This needs the full seed family of Sections 4–5 (both residue classes of ℓ mod 4, the unit ε^H, the explicit window), which Lean does not formalize. Any rate for Theorem 1.3 and Corollary 1.4 is also unformalized. | manuscript §§4–6 |
| Written proof only | Corollary 1.5 (a cutoff y(k) → ∞ on a density-one set) | manuscript §6 |
| Written proof only | Lemma 3.1 for general D, the row-class criterion (Lemma 8.1), Lemma 8.2, the six-prime configuration (Proposition 8.3) | manuscript §§3, 8 |
| Numerical observation | Forcing data for 17 ≤ k ≤ 30 (k = 31 by unit propagation only): every q ≤ √(2^k) forced, least unforced prime ≥ 0.155·2^k. One implementation with one consistency check; an independent recomputation exists only for k ≤ 16. The elimination program for k > 16 is not in `checks/`. | manuscript §8 |
| Conditional / not proved | The second construction of Section 7 is a sketch without full proof. The claim that the six-prime configuration occurs at every large k would follow from a uniform prime-tuples conjecture and is not claimed. | manuscript §§7, 8 |

The Lean seed set differs from the manuscript's (only ℓ ≡ 1 mod 4, a Pell unit of discriminant (2u)²D, a window obtained by continuity). It gives a positive share of seeds among the primes, which is enough for density zero and for a logarithmic rate, but not for the exponent σ_p. Details are in `lean/README.md` and in §9 of the manuscript.

## Prior work

Corrádi and Kátai (Arch. Math. 20 (1969) 24–29) note on p. 25 that χ₋₄ is hostile at every 2^s, and introduce functions of "character type". We have not found an earlier statement of Theorems 1.2–1.6 in the sources checked:

- Corrádi–Kátai 1969, full text (pp. 24–29). Pages 26–29 contain their Theorem 1 (liminf h_f(n)/n ≥ −1/3 for completely multiplicative ±1 f with C(f) = Σ_{f(p)=−1} 1/p < ∞, with a unique extremal f), Theorem 2 (h_f(n) = Δ_f(n)·n + o(n) when C(f) < ∞), Theorem 3 (limsup |h_f(n)|/√n ≥ 1 for every ±1 f) and Conjecture 2. None concerns centres 2^s or a classification of signs. Theorems 1 and 2 need C(f) < ∞, which fails for χ₈, χ₋₄ and χ₋₈. The only overlap is the χ₋₄ example on p. 25, which the manuscript credits;
- Mangerel, IMRN 2024 (arXiv:2404.12117) and arXiv:2412.17199; Mangerel, arXiv:2502.16014;
- Krishnamoorthy, arXiv:2608.13266;
- De Koninck–Kátai, Annales Univ. Sci. Budapest. Sect. Comp. 45 (2016), pp. 75–76; De Koninck–Germán–Kátai 2015 (known only through quotations);
- de Weger, Integers 14 (2014) A35, which uses the same principal-ideal argument for the single split 1 + (2^n − 1);
- Tian–Yang, arXiv:2611.10499 (abstract); Bujold–Taylor-Daoust, arXiv:2607.22363 (abstract); Kasjan–Klurman–Lemańczyk, arXiv:2505.07277 (abstract); Kátai–Phong 2021 (abstract);
- keyword searches for the phenomenon and for papers citing Corrádi–Kátai.

The search was bounded, and representations of powers of two by binary quadratic forms (Ramanujan–Nagell type) were not surveyed. A specialist may regard the transport identity and the row-class criterion as folklore. The Lean proof of Vinogradov's theorem was compared with the Lean repositories gersh/ternary-goldbach-lean, kimihiro64/bombieri-vinogradov and PrimeNumberTheoremAnd; no declaration was ported. The prime number theorem in progressions under `lean/GoldbachFormal/Dyadic/PNT/` is adapted from PrimeNumberTheoremAnd and Mathlib, with attribution.

## Contents

- `paper/`: `dyadic_signs.tex`, the compiled `dyadic_signs.pdf` (14 pages) and `build.sh`.
- `lean/`: Lake project with the libraries `GoldbachFormal` and `GoldbachReview`, and `Audit.lean`. See `lean/README.md`.
- `checks/`: Python checkers for the manuscript's computations, the certificate for Theorem 1.6 (`data/c5_certificate.txt`), and their outputs (`outputs/`). `c5_rows.py` built the certificate from an order table that is not included, so it cannot be rerun from this folder; `verify_c5_cert.py` re-checks the certificate with no other input, and imports helper functions from `c5_rows.py`.
- `VERIFICATION.md`: what was replayed for this folder, with commands, outputs and hashes.

## How to verify

Lean (needs `elan`):

```sh
cd lean
lake exe cache get && lake build && lake env lean Audit.lean
```

Every `#print axioms` line must show a subset of `[propext, Classical.choice, Quot.sound]`.

Checkers (Python 3.10 or later; `merge_check.py`, `table.py`, `tp_check.py`, `starred_seeds.py` and `coverage.py` need `mpmath`):

```sh
cd checks
python3 -I -B merge_check.py
python3 -I -B table.py
python3 -I -B test_corn.py
python3 -I -B small_elim.py 16
python3 -I -B examples.py
python3 -I -B tp_check.py
python3 -I -B starred_seeds.py
python3 -I -B coverage.py
python3 -I -B verify_c5_cert.py data/c5_certificate.txt   # about 13 minutes
```

Paper (pdfLaTeX from TeX Live 2026, three passes; the build fixes the PDF timestamp, so the same TeX Live release reproduces the PDF byte for byte):

```sh
sh paper/build.sh
```

File integrity: `shasum -a 256 -c SHA256SUMS`.

## AI disclosure

Produced with substantial assistance from AI systems (Anthropic Claude, OpenAI Codex), which drafted proofs, Lean code and checkers. All review to date is by AI systems; no human specialist has refereed this work. The Lean statements are kernel-checked; the written proofs are not. For the Preprint 1 release of 13 December 2026, Claude Code (Anthropic) revised the abstract and three sentences of the manuscript as listed in `VERIFICATION.md`, checked the proofs of Sections 2 to 6 by hand, and replayed the checks recorded there. No priority is claimed. The literature search described under Prior work was bounded.

## Licence

See `LICENSE`: MIT for code, CC BY 4.0 for text and figures. Files adapted from Mathlib and PrimeNumberTheoremAnd keep their Apache-2.0 headers.
