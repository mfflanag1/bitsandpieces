# Unconditional Finite-Range Divisor-Graph Trace Bounds and Effective Polynomial Corrádi–Kátai Estimates at Powers of Two

**A self-contained finite-range trace theorem, effective polynomial Corrádi–Kátai bounds at $2^k$, and the sharp $1/9$ hypergraph barrier.** Author: Maxwell Flanagan. Draft of November 2026.

For an integer $N \ge 2$, the Corrádi–Kátai sum of the Liouville function $\lambda(n) = (-1)^{\Omega(n)}$ is $C(N) := \sum_{0 < m < N} \lambda(m)\lambda(N - m)$. This folder ships a self-contained finite-range divisor-graph trace theorem (`Theorem 1`), an unconditional, fully effective, GRH-free and Siegel-free polynomial-in-$k$ bound for $C(2^k)$ (`Theorem 2`) with linear, bilinear, small-radical, rough-odd, and power-exceptional extensions (`Theorem 3`), and a sharp $1/9$ architectural barrier for $r$-uniform ($r \ge 2$) multi-band divisor-hypergraph trace methods (`Theorem 4`).

**Goldbach Conjecture status: unproved.** Nothing in this folder breaks the parity barrier for binary Goldbach or estimates $\sum_{p < N} \lambda(N - p)$ at a fixed even centre. Every positive theorem concerns correlations of the Liouville function $\lambda$.

## Main statements

Numbering follows `paper/corradikatai_powers_of_two.pdf`.

1. **Finite-range non-periodic divisor-graph trace bound (Theorem 1, §2).** Proved completely from scratch using only elementary combinatorics, CRT, Chebyshev's prime upper bound (1852), and Mertens' theorem (1874), with zero logical reliance on unrefereed preprints. Replaces periodic modulus thresholds of size $\exp(e^B)$ by the finite-range threshold $N, X \ge \exp(B^2(\log B)^3)$ via exact block compression (Lemma 2.1), Active-Set Conditioning with Double Bonferroni truncation at scale $B(\log B)^2$ (Proposition 2.17), exact finite-$X$ multiplicative moments (2.24), and grid-shift averaging (§2.8). Simultaneously removes three factor-of-$2$ losses in the earlier two-band tree-cylinder trace ledger, raising the relative graph-saving ratio $\gamma_{\mathrm{gr}}/\varepsilon$ from $1/41$ to the sharp ceiling $1/9$.
2. **Effective polynomial-in-$k$ Corrádi–Kátai bound at $2^k$ (Theorem 2, §3).** Relying exclusively on Theorem 1 and journal-refereed effective published inputs `E1–E12` (zero GRH, zero Siegel, zero Siegel–Walfisz, zero unrefereed preprints): for every $\delta > 0$, there exist effectively computable $C_{\mathrm{eff}}(\delta), k_0^{\mathrm{eff}}(\delta) > 0$ such that for all $k \ge k_0^{\mathrm{eff}}(\delta)$,
   $$|C(2^k)| \;=\; \left|\sum_{0 < m < 2^k} \lambda(m)\lambda(2^k - m)\right| \;\le\; C_{\mathrm{eff}}(\delta)\, 2^k\, k^{-6.2500\times 10^{-5} + \delta},$$
   with onset $\log\log k_0^{\mathrm{eff}} \ge 1.14\times 10^8$ in Regime III (approaching the exact $1/9$ ceiling $1/14718 \approx 6.7944\times 10^{-5}$). Regimes I and II give effective exponents $2.5000\times 10^{-7}$ and $1.4750\times 10^{-5}$.
3. **Downstream effective bounds (Theorem 3, §3.4).** Under the same effective published inputs `E1–E12`:
   - *Linear correlations (Part 1):* $|\sum_{c_1 2^k < m \le c_2 2^k} \lambda(2^k - u_1 m)\lambda(2^k - u_2 m)| \le C_{\mathrm{eff}}(u_1, u_2, \delta)\, 2^k\, k^{-3.1250\times 10^{-5} + \delta}$.
   - *Bilinear correlations (Part 2):* With $\kappa_Z = 2.41\times 10^{-4} \ge 2\gamma_{\mathrm{gr}}$ (Regime III-Bilin), at height $U(k) = \lfloor k^{2.0000\times 10^{-5} - \delta}\rfloor$ and $V = \lfloor 2^k / (8 U(k))\rfloor$, $\sup_{|\alpha_u|, |\beta_v| \le 1} |\sum_{u \sim U(k)} \sum_{v \sim V} \alpha_u \beta_v \lambda(2^k - uv)| \le C_{\mathrm{eff}}(\delta)\, U(k) V\, k^{-1.0000\times 10^{-5} + \delta}$.
   - *Small-radical centres (Part 3):* $|C(N)| \le C_{\mathrm{eff}}(P_1, A, \delta)\, N\, (\log N)^{-6.2500\times 10^{-5} + \delta}$ for all $N \in \mathcal{N}_{\mathrm{rad}}(P_1, A)$ whenever $A < 2 - 2\eta - \frac{4.75\varepsilon + 4\kappa_Z}{2}$ (`= 1.996634` in Regime III; conditional on Siegel's theorem for $A \ge 2$).
   - *Rough-odd and power-exceptional bounds (Part 4):* On $\mathcal{R}_{\mathrm{odd}}(X, \delta)$, $|C(N)| \le C_{\mathrm{eff}}(\delta, \delta')\, N\, (\log N)^{-6.2500\times 10^{-5} + \delta'}$ holds outside at most $O_{\delta,\delta'}(X\exp(-(\log X)^{0.7070 - \delta'}))$ exceptions (or $0.97738 - \delta'$ in Regime I). On $\mathcal{N}(P_1) \cap [X/2, X]$, excluding multiples of $q_{\mathrm{LS}}^{(1)}(X)/g$ ($g \le Q_0(B)$) for the at-most-one Landau–Page modulus at scale $Q_1 = \exp(B^{1.5})$ (the scale-$Q_2$ modulus at $X^{\varepsilon_1^{120}}$ is absorbed automatically in Regime III; both are excluded explicitly in Regime I) gives the same bound outside $O_{P_1,\delta'}(X\exp(-(\log X)^{0.7070 - \delta'}))$ exceptions.
4. **Sharp $1/9$ universal architectural barrier (Theorem 4, §4).** Across all $r$-uniform ($r \ge 2$) divisor-hypergraph trace architectures on arbitrary disjoint prime subsets $C_{\mathrm{tot}} \sqcup Z \subset [P_0, e^B]$ with arbitrary positive vertex/edge weights (including $K$-band or interleaved cores) paired with the Mertens pivot ceiling and $C_{\mathrm{tot}}$-free density barrier:
   - every good $r$-hyperedge contributes at most $\max_{A_j > 0} \prod_{j=1}^r \frac{A_j^{1/r}}{1 + A_j} = \frac{(r-1)^{r-1}}{r^r} \le \frac{1}{4}$, uniquely maximized at $r = 2$, $A_1 = A_2 = 1$;
   - $\gamma_{\mathrm{gr}}/\varepsilon \le \frac{f^*(r)}{2 + f^*(r)} \le \frac{1}{9}$ ($c^*/\varepsilon \le 2/9$), capping the effective Iwaniec/KMT Proposition 9.2 exponent at $1/14718 \approx 6.7944\times 10^{-5}$ and the KMT Theorem 1.3 Abel exponent at $4/441 \approx 9.0703\times 10^{-3}$.

## Status

| Category | Result | Lean name(s) / remark |
|---|---|---|
| **Lean-certified** | Theorem 4 (Part 1): general $r$-term AM–GM bound ($r \ge 2$), strict inequality away from $1/(r-1)$, attainment, strict monotonicity $f^*(r+1) < f^*(r)$, and unique maximality $f^*(2) = 1/4$ | `HypergraphBarrier.single_factor_pow_bound`, `single_factor_pow_strict`, `single_factor_rpow_bound`, `single_factor_rpow_strict`, `hypergraph_amgm_bound`, `hypergraph_amgm_strict`, `hypergraph_amgm_attained`, `hypergraphCeiling_two`, `hypergraphCeiling_three`, `hypergraphCeiling_four`, `hypergraphCeiling_strict_step`, `hypergraphCeiling_le_quarter`, `hypergraphCeiling_unique_max_two` |
| **Lean-certified** | Theorem 4 (Part 2): 2-band and $K$-band charging LP barriers $\gamma_{\mathrm{gr}}/\varepsilon \le 1/9$ ($c^*/\varepsilon \le 2/9$), exact rational ceilings $1/14718$ and $4/441$ with attainment, and $> 4.26\times$ gain over $1/41$ | `HypergraphBarrier.two_band_one_ninth_barrier`, `two_band_cstar_two_ninths`, `k_band_hypergraph_barrier`, `iwaniec_effective_ceiling_one_ninth`, `iwaniec_effective_ceiling_attained`, `kmt13_abel_ceiling_one_ninth`, `kmt13_abel_ceiling_attained`, `ceiling_boost_over_one_fortyfirst` |
| **Lean-certified** | Theorem 1(2) Grid-Shift Averaging identity and exact finite-$X$ multiplicative moment bound (2.24) without $Q_S$-periodicity, plus their combination | `GridShiftAverage.card_boundary_shifts`, `grid_shift_average_exact`, `finite_X_W_moment_le`, `grid_shift_average_W_bound` |
| **Lean-certified** | Lemma 2.16(2) exact binomial identity & bound, and Lemma 3.6 absence of real primitive characters for $16 \mid q^*$ | `GridShiftAverage.binomial_double_choose_eq`, `binomial_double_choose_le`, `five_pow_two_pow_mod`, `one_add_two_pow_is_square_mod`, `real_char_imprimitive_mod_sixteen_dvd` |
| **Lean-certified** | Exact rational admissibility, $R_{\mathrm{coeff}} > 0$, $z_1 < (1-\varepsilon)/200$, $\kappa_Z \ge 2\gamma_{\mathrm{gr}}$, $A_{\mathrm{rad}}$, and $1 - 60 z_1$ certificates for Regimes I, II, III, III-Bilin, plus real $g_{\mathrm{lo}}(\alpha_{\mathrm{in}})\eta > \gamma_{\mathrm{gr}}$ | `ParameterCerts.regimeI_valid`, `regimeII_valid`, `regimeIII_valid`, `regimeIIIBilin_valid`, `regimeIII_headline_certs`, `regimeIIIBilin_headline_certs`, `regimeI_II_thresholds`, `raw_lower_bound_all_regimes` |
| **Written proof only** | Theorem 1 (§2: full finite-range tree-cylinder trace induction, Lemmas 2.1–2.23, Props. 2.12, 2.15, 2.17) | Not formalized in Lean beyond the Grid-Shift, finite-$X$ moment, and binomial cores above. Finite toy instances of Lemmas 2.1–2.4, 2.7, 2.9, 2.13, 2.16, 2.18–2.19, 2.21 and non-periodic spectral probes are tested in `checks/verify_corradikatai.py`. |
| **Written proof only** | Theorems 2 & 3 (§3: Rankin–Bonferroni raw bound, effective major-arc localization, Abel summation, effective opening of KMT Prop. 9.2, downstream assembly) | Not formalized in Lean beyond Lemma 3.6 and the parameter/raw-tail certificates above. Finite checks of Lemma 3.6, the Proposition 3.5 Abel identity, and all parameter margins are in `checks/verify_corradikatai.py`. |
| **Black-box published inputs** | Journal-refereed effective theorems `E1–E12` (Table 1 of the paper): Chebyshev (1852), Mertens (1874), Pólya–Vinogradov (1918), Dirichlet (1839), Landau–Page (1918/1935), effective PNT/Vinogradov–Korobov/explicit formula, Vinogradov (1937) & Type II, Iwaniec (1974 Thm 2), Huxley (1972/1975) & Jutila (1977), Balog–Granville–Soundararajan (2013 Cor. 2.2) & Shiu (1980), Koukoulopoulos (2013), Klurman–Mangerel–Teräväinen (2023) | Used in their published forms (with KMT's two ineffective §7.3 calls replaced effectively in §3.3). Not formalized in Lean. |

## How to verify

Lean (Lean 4.32.1, Mathlib v4.32.1, pinned in `lean/lake-manifest.json`):

```
cd lean
lake exe cache get && lake build && lake env lean Audit.lean
```

`Audit.lean` runs `#print axioms` on all 38 headline declarations. Every declaration must report only a subset of `[propext, Classical.choice, Quot.sound]`. The Lean sources contain no `sorry`, `admit`, `axiom` declaration, or `native_decide`.

Paper:

```
cd paper
latexmk -pdf corradikatai_powers_of_two.tex
```

Python checker (standard library only, no third-party packages required):

```
cd checks
python3 -I -B verify_corradikatai.py
```

Saved checker output is in `checks/out/verify_corradikatai.out`. `VERIFICATION.md` records the staging replay. `SHA256SUMS` (and `lean/SHA256SUMS`) cover every file.

## Layout

- `paper/`: LaTeX source (`corradikatai_powers_of_two.tex`) and compiled `corradikatai_powers_of_two.pdf` (34 pages).
- `lean/`: Lake project (`CorradiKatai`). Library root `CorradiKatai.lean`, modules `CorradiKatai/{HypergraphBarrier,GridShiftAverage,ParameterCerts}.lean`, axiom audit `Audit.lean`, and `lean/SHA256SUMS`.
- `checks/`: standalone standard-library verification script `verify_corradikatai.py` and saved output `out/verify_corradikatai.out`.
- `LICENSE`, `README.md`, `VERIFICATION.md`, `SHA256SUMS`.

## Prior art and attribution

- **Corrádi–Kátai (1969)** formulated the conjecture $C(N) = o(N)$. Unconditional prior bounds include $|C(N)| < N - 1$ (Mangerel 2024) and $|C(N)| \le \delta N$ outside $O_\delta(X/(\log X)^A)$ exceptions (Krishnamoorthy 2026).
- **Two-band tree-cylinder framework:** Full scholarly attribution is given to the unrefereed OpenAI preprint *"Ordinary two-point correlations of multiplicative functions"* (September 2026, cited as `[OpenAI26]`), as well as Helfgott–Radziwiłł (2021) and Pilatte (2026), for the divisibility-graph and conditional cylinder-sieve architecture. Section 2 of the paper gives a self-contained finite-range non-periodic proof with zero logical reliance on unrefereed preprints.
- **Analytic inputs:** The character-variance engine builds directly on Klurman–Mangerel–Teräväinen (2023, *Proc. LMS* 127), Iwaniec (1974, *Invent. Math.* 23, Thm 2), Balog–Granville–Soundararajan (2013, *Ann. Math. Qué.* 37, Cor. 2.2), Koukoulopoulos (2013, *Compos. Math.* 149), Huxley (1972/1975), Jutila (1977), and classical effective zero-free region / Landau–Page / Dirichlet bounds.

No human specialist has screened this work for completeness of prior-art coverage or validity of the written analytic proofs.

## Provenance and AI disclosure

Produced with substantial assistance from AI systems (**Google Gemini**, building on earlier research notes drafted with **Anthropic Claude** and **OpenAI Codex**), which developed the finite-range localization, sharp cancellation improvements, effective KMT opening, barrier proof, Lean 4 formalization, LaTeX manuscript, and Python verification suite. All review to date is by AI systems (including an independent adversarial AI referee pass whose downstream fixes are incorporated); **no human specialist has refereed this work**. The Lean statements are kernel-checked; the written analytic proofs are not.

## License

Code (Lean, Python) is MIT. Text and figures are CC BY 4.0. See `LICENSE`.
