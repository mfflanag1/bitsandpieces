# Uniform residue-class dispersion upgrades, the sharp prime-pair collar (23/288, 1/10), and a fixed-centre rough Chen theorem with exponent 0.21040

Maxwell Flanagan, November 2026.

This note unconditionally supersedes `rough-chen-20912`, advancing the fixed-centre rough Chen exponent from `0.20912` to **`0.21040`** and boosting the certified constant at `0.20912` by more than **`89.3x`**, while relying **exclusively on peer-reviewed published analytic number theory inputs** (zero Lichtman v1 / zero unrefereed preprints). Neither Goldbach's conjecture nor any parity-barrier breach is claimed.

## Main statements

Let $I = [N/2, 3N/4]$ ($|I| = N/4$), $H(N) = |I|\,\mathfrak{S}(N)/\log^2 N = \frac{1}{4}\,\mathfrak{S}(N) N/\log^2 N$ with $\mathfrak{S}(N) = 2C_N$ the Goldbach singular series, and
$$C_g(N) = \#\{p \in I \text{ prime} : N - p \text{ is prime, or } N - p = p_1 p_2 \text{ with primes } p_1, p_2 > N^g\}.$$

1. **Lemma S1 (Single-level $|a|$-uniform Deshouillers–Iwaniec without $(a', rs) = 1$).** Using Assing–Blomer–Li's oldform Fourier-coefficient factorization (`[ABL21, Lemma 3.1]`), which requires $(r, s) = 1$ and $(a' n_2, n_1) = 1$ but never $(a', rs) = 1$, together with independence of the twist phase from $(Q_1, d, f)$, we decouple $a'$ from $m$ across Maaß, holomorphic, and Eisenstein spectra at level $rs$ with loss $(a' n_2/K)^{7/64}$.
2. **Theorem B (All-$a$ upgrade of Maynard I Proposition 8.3).** Inserting Lemma S1 into Maynard's dispersion framework together with a pre-Poisson truncation of $d \mid (q, a)$ at $d \le x^{\eta_0}$ inside $S_4$ and flat-phase 1D/3D Bezout partial summation upgrades `[MayI, Proposition 8.3]` uniformly to **all $0 < |a| \le C_0 x$** with **identical** exponent inequalities to the fixed-$a$ theorem.
3. **Theorem A, Corollary A.1, and Proposition 4.1.** Dyadic Mellin flat-phase separation combined with `[ABL21, Theorem 2.3]` upgrades `[BFI86, Theorem 5*]` to all $0 < |a| \le C_0 x$ for factored modulus weights $\gamma_q \lambda_r$ (Theorem A) and in absolute-value form $|\Delta(q; a)|$ at $R = 1$ (Corollary A.1), and proves the exact all-$a$ threshold $2d < t < (25 - 128d)/192$ ($25/192$ at $d = 0$) for `[BFI86, Theorem 3]` (Proposition 4.1).
4. **Theorem 1 (Sharp all-$a$ prime-pair collar $(23/288, 1/10)$).** For $f \in \{\Lambda, \mu, \lambda\}$, $q_1 \in (23/288, 1/10)$ (strictly breaching $1/12 = 24/288$, width ratio $29/24$ over $(1/12, 1/10)$), and $0 \le d < d_{\max}(q_1)$, we prove uniform all-$a$ ($0 < |a| \le C_0 x$) equidistribution over prime-pair moduli $p_1 p_2 \asymp x^{1/2+d}$ using **strictly legal absolute-value engines only** (never factored Theorem A at $R > 1$). Across $(0, 23/288)$, the $k = 4$ witness $(\frac{25}{192}+\varepsilon, (\frac{167}{576}-\frac{\varepsilon}{3})^3)$ survives every peer-reviewed all-$a$ engine, proving that $23/288$ is a sharp barrier.
5. **Theorem 2 (Unconditional fixed-centre rough Chen theorem with $g = 0.21040$).** Keeping Wu's double-sieve shell constants ($h_3 = 0.007561690123$, $H_2 = 0.019442025575$), strip parameters ($b = 0.1532$, $a = 0.1898$), and debit parameters ($c = 0.43$, $\Theta_{\mathcal{D}} = 0.5126$) from `rough-chen-20912` completely unchanged, replacing Maynard III Proposition 5.3 alone by $\max(\text{Maynard III Prop. 5.3},\, \text{Theorem B})$ on the switched 3-prime and 4-prime reverse sums (without needing Rosser–Iwaniec well-factorability on Theorem B's cells) proves unconditionally for all sufficiently large even $N$:
   - at **$g = 0.20912$**: $C_{0.20912}(N) \ge c\,H(N)$ for every $c < 9.042 \times 10^{-3}$ (**$> 89.3\times$** over `rough-chen-20912`);
   - at **$g = 0.21036$**: $C_{0.21036}(N) \ge c\,H(N)$ for every $c < 2.580 \times 10^{-4}$ ($c/4 < 6.451 \times 10^{-5}$ in $\mathfrak{S}(N)N/\log^2 N$, improving on `0.20912` in both $g$ and $c$);
   - at **$g = 0.21040$**: $C_{0.21040}(N) \ge c\,H(N) = \frac{c}{4}\,\mathfrak{S}(N)N/\log^2 N$ for every **$c < 4.43 \times 10^{-5}$** ($c/4 < 1.107 \times 10^{-5}$).

The constants are ineffective (no explicit $N_0(c)$ is computed).

## Status

| Category | Item | Evidence |
|---|---|---|
| **Lean-certified** | Exact rational/algebraic cores of Lemma S1, Theorem B (Lemma 18.9 miracle cancellation, negative margins `max = -13/320`, universal ceiling `Q < 153/256 < 3/5`, witness kills), Theorem A & Corollary A.1 reductions, Proposition 4.1 (`2d < t < (25 - 128d)/192`, including `2d < t < 4d`), Theorem 1 collar geometry & gap repair, sharp `(0, 23/288)` barrier witness against all engines, and Theorem 2 strip mark multiplicity & sieve domains (`s ∈ [3, 5]`, `s_q ∈ [2, 4]`) | `lean/` (`RoughChen21040`, Lean 4.32.1 + Mathlib v4.32.1): **27** kernel-checked theorems across `DispersionExponents.lean` (15) and `CollarAndBarrier.lean` (12); zero `sorry`, `admit`, `axiom`, `native_decide`; all 27 `#print axioms` lines report `[propext, Classical.choice, Quot.sound]`. |
| **Written proof only** | Analytic proofs of Lemma S1, Theorem B, Theorem A, Corollary A.1, Proposition 4.1, Theorem 1, and Theorem 2 | `paper/rough_chen_21040.pdf`. Audited by an independent zero-shared-code adversarial AI referee against primary published sources (all substantive and expositional fixes incorporated and re-audited to a passing verdict). **Not human-refereed.** |
| **Certified numerics (`checks/`)** | Cusp Kloosterman & `[ABL21, Lem 3.1]` phase tests, brute-force $L^2$ check of `(4.4)`, continuous exact-`Fraction` branch-and-bound on `(23/288, 1/10)` (`5,588` boxes, `0` survivors), 200-point barrier check (`0/200` holes), and rough-Chen enclosures for `0.20912`, `0.21036`, `0.21040` | `checks/verify_rough_chen_21040.py` (`python-flint` 128-bit `arb` ball arithmetic, 12,000 exact `arb` bins with sparse-table range min/max, IEEE-754 monotone cell bounds with `1 ± 10⁻⁹` guard). Recorded output in `checks/out/verify_rough_chen_21040.out`. |
| **Black-box inputs (published, peer-reviewed only)** | Assing–Blomer–Li 2021, Atkin–Li 1978, Blomer–Milićević 2015, Bombieri–Friedlander–Iwaniec 1986, Buchstab 1937, Chen 1973, Deshouillers–Iwaniec 1982, Drappeau 2017, Friedlander–Iwaniec 2010, Heath-Brown 1982, Iwaniec 1980, Kim–Sarnak 2003, Kowalski–Michel–VanderKam 2002, Maynard I & III 2025, Pan–Ding 1979, Shiu 1980, Wu 2004, Young 2019 | Zero unrefereed preprints; zero Lichtman v1 (`arXiv:2309.08522`). All hypotheses checked against the published texts by AI systems. |
| **Not claimed** | Goldbach's conjecture, any parity-barrier breach, or prime-pair equidistribution below `23/288` | Explicitly unproved; `23/288` is proved to be a sharp barrier for the current all-$a$ peer-reviewed engine suite. |

Steps a human analytic number theory specialist should audit first: (1) the $(a', rs) > 1$ oldform basis-completion step `(1.5)` across Maaß, holomorphic, and Eisenstein spectra in Lemma S1; (2) the pre-Poisson $d > x^{\eta_0}$ truncation `(2.3)` and zero-$+1$ shrinkage in Theorem B; and (3) the $L^2$-squared shrinkage `(4.4)` in Proposition 4.1.

## How to verify

**Lean 4.32.1** (Mathlib `v4.32.1`, pinned in `lean/lake-manifest.json`):

```sh
cd lean
lake exe cache get && lake build && lake env lean Audit.lean
```

`Audit.lean` checks and prints axioms for all 27 headline theorems; every declaration must depend only on `[propext, Classical.choice, Quot.sound]`.

**Paper** (TeX Live, `latexmk`):

```sh
cd paper && latexmk -pdf rough_chen_21040.tex
```

**Python verification suite** (Python 3.10 with `checks/requirements.txt`; ~1 minute on a laptop):

```sh
cd checks && python3 -I -B verify_rough_chen_21040.py
```

Expected: `ALL 5 TESTS PASSED` (exit code `0`), certifying `0` real survivors across `5,588` continuous exact-`Fraction` B&B boxes, `0/200` barrier holes, and `C(0.21040) in [4.430925e-05, 3.461982e-04]`.

Checksums for every shipped file are recorded in `SHA256SUMS` and `lean/SHA256SUMS` (`shasum -a 256 -c SHA256SUMS`). Replay details are in `VERIFICATION.md`.

## Layout

- `paper/`: `rough_chen_21040.tex` and compiled `rough_chen_21040.pdf`.
- `lean/`: Lean 4.32.1 Lake project (`RoughChen21040.lean`, `RoughChen21040/DispersionExponents.lean`, `RoughChen21040/CollarAndBarrier.lean`, `Audit.lean`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `SHA256SUMS`).
- `checks/`: self-contained `verify_rough_chen_21040.py`, `requirements.txt`, and recorded output `out/verify_rough_chen_21040.out`.

## Provenance and AI disclosure

Produced with substantial assistance from AI systems (Google Gemini, Anthropic Claude, OpenAI Codex), which drafted the proofs, LaTeX manuscript, Lean formalization, and Python verification suite. Prior to staging, the proofs and numerical claims underwent an independent zero-shared-code adversarial AI audit that identified three substantive proof bugs and several expositional/normalization slips; every item was repaired and re-audited to a passing verdict before staging. All review to date is by AI systems; no human specialist has refereed this work. The Lean statements are kernel-checked; the analytic written proofs are not machine-checked.

## License

Code (Lean, Python): MIT. Text and figures: CC BY 4.0. See `LICENSE`.
