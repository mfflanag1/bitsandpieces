# Verification record

Date: 2026-11-26. Staging replay and referee report by an AI system (Anthropic Claude). This is the first AI referee pass on these proofs, and no human specialist has reviewed them.

## Referee verdict

**(A) Localized Chen bounds and transport to source progressions: accepted as a written proof.** It is conditional on the cited classical theorems. No FATAL or SERIOUS issue was found.

- The sieve uses level `D = N^0.495`. Every modulus that occurs is `Wd` or `hd` with `W, h <= N^0.001`, so it is at most `N^0.496`, strictly below `1/2` with power slack.
- Each Bombieri–Vinogradov use takes the maximum over reduced residues. The fixed class therefore never pushes the level past `1/2`.
- Chen switching applies the upper linear sieve at `s = 2` (`F(2) = e^gamma`) to `N - n`, where `n` is a physical triple or a balanced semiprime. The distribution input is convolution Bombieri–Vinogradov with a power-size prime factor that satisfies Siegel–Walfisz.
- The weight was rechecked case by case (Lemma 2.1 of the paper): `w(n) <= 1[n Chen endpoint]` for squarefree rough `n`, using `3b = 1` and `a + 3b > 1`.
- The four normalized terms match the classical Chen integrals with `a = 0.108`, `b = 1/3`, `theta = 0.495`:
  - base `2 f(theta/a)/theta`, where `f(s) = s f(s)/(2e^gamma)`;
  - mark cost `int F((theta-t)/a) dt/(t(theta-t))`;
  - triple cost `theta^-1 int log((1-t-b)/b) dt/(t(1-t))`;
  - balanced cost `2 log(.51/.49)/theta`.
- The transport rests on two steps:
  - the exact Parseval projection, re-derived here, plus the large sieve, which gives variance `<< (U/K + R) U`;
  - Markov's inequality on aggregated remainders over `h <= N^0.001`.
- The source count per cell, `<< N/R^2`, uses `gcd(r, 210(r-1)) = 1`.

**(B) Minimum gcd and its variants: accepted as a written proof.** It is conditional on Theorem 1.2 with a fixed wheel and on classical sieve inputs. No FATAL or SERIOUS issue was found.

- The wheel argument is correct: a nonroot `g` and `-g` are both nonroots because `k` is even, and they are distinct mod `l`.
- The Lean lemma supplies `D_k | gcd` and local exactness.
- The two-form Selberg bound has an absolute constant. Its key step is Markov's inequality on `E[log d] <= 2 log z + O(1)` with `z = N^0.02` and `xi = N^0.1`, which keeps `G(xi) >= 0.59 G(inf)`.
- The local factors at the wheel primes reproduce `S(NW)/(phi(W) S(N))` exactly.
- The Brun–Titchmarsh sum over `u` in a class mod `l <= N^0.04` is `<= 9/(l-1)`.
- The large-prime tail is `O_k(N^0.97)` by the per-`u` prime-factor count.
- The order of choices is right: blocks, then `K`, then `N`.
- The `k = 2` local conditions at 8/32, 9 and 5/25 were re-derived by hand and are also checked exhaustively by `check_primitive.py`.

## Numbered issues

There are no FATAL or SERIOUS issues. All issues below are MINOR.

1. **Short windows in convolution BV.** `TRANSPORT.md` and `OFFSET.md` say only "upper rectangular covers / outer boxes". They do not say how the *remainder* sum `sum_k Delta(beta; k)` is controlled on boundary cells, as opposed to the main term.
   - Fixed in the paper, Lemma 2.2. Cells of ratio `1 + L^{-A-B-10}` are used. The `l_2 < l_3` wall is removed by counting ordered pairs and subtracting squares. The boundary discrepancy sequence lies in two intervals of length `O(delta N)`, so its contribution is `<< delta N L + N^0.496`.
2. **Divisor weights and multiplicity across `h`.** The sources only gesture at these ("Cauchy–Schwarz and divisor moments").
   - Fixed: Lemma 2.2 makes the Cauchy–Schwarz step explicit, using the trivial bound `Delta << N/phi(k) + 1`. The sum over `h <= N^eta` and the uniform Proposition 2.6 are stated explicitly, and the exceptional set is defined in Proposition 3.4.
3. **Range of `R` in the Chebyshev step.** `TRANSPORT.md` writes `R <= N^{1-eps}`, while `COMPLETED_AUDIT.md` writes `R <= Y/L^{A+6}`. Both are correct.
   - The paper states `R <= N^{3/5}`, which covers sources (`R <= 210 sqrt N`), with `K = L^{A+12}`.
4. **Constants.** All the constants hold:
   - `PRIMITIVE_CHEN.md` uses `c0 = .004`, from a length-`N/5` interval. Taking `J = I` (length `N/4`) gives `c0 = .0075`, and the paper uses that.
   - The small-modulus constant is proved at `0.03`; the sources said `.02`.
   - The large-modulus constant is `0.02`.
   - The corollary constant, in units of `S(NQ)Y/(phi(Q)L^2)`, is `0.004`.
5. **Balanced cost rounding.** `TRANSPORT.md` states the balanced cost as `.161639`, while the checker prints the outward ceiling `161638` millionths. The text is the weaker rounding, so this is harmless; the paper reports the checker values.
6. **Wheel density exponent.** `PRIMITIVE_CHEN.md` gives the wheel density as `(log K)^{-(k+1)}`; the direct count gives `(log K)^{-k}`. Either suffices.
7. **"Least possible" gcd needs Dirichlet.** The claim that `D_k` is the least possible gcd needs primes in the nonroot classes, i.e. Dirichlet's theorem. This is noted implicitly; the Lean part certifies only the local exactness.
8. **Lean source header.** The header of `lean/PrimitiveGcd/Basic.lean` cites a research-log path that is relative and not shipped. It was left unchanged so that the certified hash `f71663f2...` is preserved.
9. **Changed import lines in the checkers.** Two staging copies of checkers have changed import lines, because `python3 -I` drops the script directory from `sys.path`:
   - `check_offset.py` loads `weighted_check.py` from its own directory. The original loaded it from the research tree.
   - `check_diagonal_test.py` loads `prime_table` from the sibling `check_primitive.py` through `runpy`.

   No computational line was changed. The other four checkers are byte-identical to their sources (`diff -q`).
10. **Scope exclusions.** Three items are mentioned in the README and paper but not proved here:
    - `RESERVOIR.md` (typical-centre coefficient and replacement set). It depends on an unshipped major/minor-arc calculation and an exceptional set of centres, so it is not self-contained.
    - The stride-210 offset theorem and the conditional original-stride variant (different dimension-four sieve; outside the requested scope).
    - Fermat and Miller–Rabin remarks.
11. **Bibliography.** Page ranges are given only where known:
    - Lu–Cai (Sci. China Ser. A 42 (1999), no. 6): the page range was not verified, so it is omitted.
    - Halberstam (Astérisque 24–25) and Motohashi (Proc. Japan Acad. 52): only the starting pages 281 and 273 are given.
12. **Sieve delay-equation integration.** It was replayed (`check_offset.py` → `weighted_check.sieve`) and its outward rounding was inspected:
    - Left-endpoint `U` with right-endpoint denominator for the lower `f`.
    - Ceiling for the upper `F`.
    - Cell minima of `t(theta-t)` and `t(1-t)`.

    It was not independently re-implemented.

## Replay commands and results

### Lean

Commands, run in `lean/`; `.lake/` was removed afterwards:

```
mkdir .lake && ln -s <shared formal/.lake/packages> .lake/packages
lake build --no-build Mathlib   ->  All targets up-to-date (8654 jobs).
lake build                      ->  Build completed successfully (8657 jobs).
lake env lean Audit.lean
```

The audit printed `depends on axioms: [propext, Classical.choice, Quot.sound]` for all 10 theorems:

- `mem_oddSupp`
- `D_dvd_pow_sub_one_of_coprime`
- `coprime_D_of_prime`
- `D_dvd_pow_sub_one`
- `D_dvd_gcd`
- `D_two`
- `D_four`
- `D_six`
- `padicValNat_D`
- `exists_unit_pow_ne_one`

The audit has 0 lines containing sorry, error or warning. A grep of the sources finds no `sorry`, `admit`, `axiom` declaration or `native_decide`.

The evaluation-only table (not a proof) is `[(2, 24, 946, true, 24, true), (4, 240, 903, true, 240, true), (6, 504, 861, true, 504, true)]`.

Toolchain: `leanprover/lean4:v4.32.1`, Mathlib `v4.32.1`. `PrimitiveGcd/Basic.lean` SHA-256 is `f71663f2893c1eb918aa2e63fa1ff510675caa21ea56ae23c813029df065f9a7`, identical to the certified source.

### Checkers

Commands: `python3 -I -B <file>.py` in `checks/` (Python 3.10.14). All six exited with code 0. Outputs are saved as `checks/*.out.txt`.

| Checker | Seconds | Result |
|---|---|---|
| `weighted_check.py` | 3 | Helper module; its own `verify()` prints an unrelated parameter set (net 2663 millionths > 0.001) |
| `check_transport.py` | 0 | 2,700 exact Fourier projection identities; 46,483 source classes checked against capacity `1 + N/(rQ)` |
| `check_projection.py` | 0 | 35 physical Chen rows; 4,608 projection identities via Ramanujan sums |
| `check_offset.py` | 11 | Coefficient bounds (millionths) 5171634 / 4071460 / 901360 / 161638, net 37177; offset census at `N = 2^23` (18,961 sources, `j = 1..8`, forward and inverse enumerations agree) |
| `check_primitive.py` | 0 | Local lifts for all even `N` mod 7200; `D_k` local exactness for `k <= 24`, `l <= 31`; census at five centres, e.g. `N = 2^20`: 2,026 prime pairs, 3,751 Chen semiprimes, 2,060 with gcd 24 |
| `check_diagonal_test.py` | 0 | 37 resultant evaluations, 1,012 root-pair checks, 443 inversions, 24 CRT cells (only the CRT block check bears on this note) |

### Paper

Command: `latexmk -pdf -interaction=nonstopmode -halt-on-error chen_residue_classes.tex` (TeX Live, `/Library/TeX/texbin`).

The output is 11 pages, with no errors, no warnings, no overfull or underfull boxes and no undefined references. Build artifacts were removed afterwards.

### Hygiene

- A recursive grep for absolute home-directory paths and for the local user name is empty (the STANDARD.md rule 2 checks).
- There are no e-mail addresses.
- There are no third-party PDFs.

## Hashes

`SHA256SUMS` (top level) covers every shipped file except itself. `lean/SHA256SUMS` covers the Lean project files.

## Bibliography check (26 Nov)

All 12 entries checked. Sources: arXiv API and abstract pages, Crossref (`api.crossref.org`), zbMATH Open API, publisher tables of contents, author-hosted PDFs. Recompiled with `latexmk -pdf -interaction=nonstopmode` (no errors, no undefined references or citations); auxiliary files removed; `SHA256SUMS` regenerated and checked with `shasum -a 256 -c`.

Corrections:
- Halberstam 1975: `281ff.` replaced by `281--293` (zbMATH 0307.10048).
- Lu–Cai 1999: pages 561--569 added (zbMATH 0967.11042). The zbMATH review confirms the related-work sentence: a Chen-type result in prescribed residue classes for all q ≤ N^{1/37} with few exceptions.
- Motohashi 1976: `273ff.` replaced by `273--275` (zbMATH 0355.10035).

Confirmed unchanged: Bombieri 1965, BFI 1986, Chen 1973, *Opera de Cribro*, Halberstam–Richert (LMS Monographs 4), Iwaniec–Kowalski, Jurkat–Richert, Montgomery–Vaughan 1973, and A. I. Vinogradov 1965 (zbMATH 0128.04205).
In-text locators: [HR, Ch. 11] is "Chen's theorem" (published chapter list). [BFI, Theorem 0]: confirmed. It stands at the start of §2 of the published article (Acta Math. 156 (1986)) and was read in a scan of the article during the staging checks.

Unverified fields: none in the bibliography.

PDF `paper/chen_residue_classes.pdf` SHA-256: `83e9f98d5c203730b05b387c8a9fbeb546528c0eea29ca0030ddc74ae9370e62`.
