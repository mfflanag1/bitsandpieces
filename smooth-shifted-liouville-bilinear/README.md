# Balanced Reflected Liouville Sums for Smooth Shifts and Shifted Bilinear Convolutions on the Balanced Bombieri–Vinogradov Line

Author: Maxwell Flanagan

Two unconditional theorems on shifted bilinear and divisor-weighted convolutions of arithmetic functions, proved strictly from peer-reviewed published analytic number theory (no unrefereed preprints, no Generalized Riemann Hypothesis, no Ramanujan–Petersson conjecture, and strictly excluding the retracted BFI II Lemma 2).

**Binary Goldbach remains completely open, and no parity break is claimed.** Both main theorems operate strictly in the non-parity-breaking regime of divisor-weighted reflected averages and shifted bilinear convolutions with smooth variables.

## Main statements

Numbering follows `paper/smooth_shifted_liouville_bilinear.pdf`. Throughout, $N$ is a large even integer, $L = \log N$, $\theta_{\mathrm{KS}} = 7/64$, and $\Theta = 2\theta_{\mathrm{KS}} = 7/32$.

1. **Theorem 1 (Balanced reflected Liouville sum for smooth even $N$).** For $\delta \in (0, 10^{-3}]$, $A > 0$, smooth even $N$ satisfying $P^+(N) \le N^{\eta_0(\delta)}$ ($\eta_0(\delta) \asymp \delta / \log(1/\delta)$), and dyadic scales $U_0 \le \frac{1}{4} N^{1/2-\delta}$, $V_0 \asymp N^{1/2+\delta}$,
   $$\left|\sum_{u \sim U_0} \sum_{\substack{v \sim V_0 \\ uv < N}} (\log u)\,\tau(v)\,\lambda(N - uv)\right| \ll \delta^3 N (\log N)^2 + O_{\delta, A}\!\left(\frac{N}{(\log N)^A}\right),$$
   improving the trivial $O(N (\log N)^2)$ bound by a clean cubic power $\delta^3$ with zero $\log(1/\delta)$ losses.
2. **Corollary 1.2 (Box-wise and signed cumulative $\Lambda$-in-AP bound).** Under the same smooth-$N$ hypothesis, the box-wise discrepancy sum $\sum_{V_1 V_2 \le N^{1/2+\delta}} |\sum_{v_i \sim V_i} \Delta_\Lambda(N; v_1 v_2, N)|$ (and hence the signed cumulative sum $|\sum_{v \le N^{1/2+\delta}, (v, N)=1} \tau(v) \Delta_\Lambda(N; v, N)|$) is $\ll \delta^3 N (\log N)^2 + O_\delta(N (\log N)\log\log N)$.
3. **Proposition 4.1 (Unconditional 100% off-line coverage for all even $N$).** For $\mathcal{S}_3(N) = \sum_{a_1 b_1 + a_2 b_2 = N} \alpha(a_1) \beta_1(b_1) \beta_2(a_2) \beta_3(b_2)$ with $|\alpha(a_1)| \ll_\varepsilon N^{\varepsilon'}$ ($a_1 \sim N^{\alpha_1}$) and three smooth bump weights $\beta_1, \beta_2, \beta_3$ ($a_2 \sim N^{\alpha_2}$), the Multiplicative Large Sieve combined with Poisson summation proves $\mathcal{S}_3(N) = \mathcal{M}_3(N) + O_\varepsilon(N^{1 - c(\varepsilon)})$ across **100% of the two-dimensional area** $(0, 1)^2 \setminus \{\alpha_2 = \frac{1}{2}\}$ unconditionally for **all** even $N$.
4. **Theorem 2 (Four-rung ladder on the balanced Bombieri–Vinogradov wall $\alpha_2 = \frac{1}{2}$).** On the sole unconditional frontier $\alpha_2 = \frac{1}{2}$ ($A_2 \asymp B_2 \asymp N^{1/2}$), combining Selberg–Hooley / Weil with BFI86 §13 and Assing–Blomer–Li Theorem 2.3 (plus Proposition 2.1 for smooth shifts) gives strict power saving $\mathcal{S}_3(N) = \mathcal{M}_3(N) + O_\varepsilon(N^{1 - c(\varepsilon)})$ on:
   - **All even $N$:** $\alpha_1 \in (0, \frac{2}{3} - \varepsilon) \cup (\frac{71}{96} + \varepsilon, 1)$ (1D coverage **$89/96 \approx 92.71\%$**, residual gap $[\frac{2}{3}, \frac{71}{96}]$ of width $\frac{7}{96}$);
   - **Composite $N = d_1 a_0$ with $(d_1, a_0) = 1$, $d_1 \asymp N^\beta$:** $\alpha_1 \in (0, \frac{2}{3} - \varepsilon) \cup (\frac{103}{144} + \varepsilon, 1)$ (**$137/144$**, gap $\frac{7}{144}$) at $\beta = \frac{1}{3}$, and $\cup (\frac{45}{64} + \varepsilon, 1)$ (**$185/192$**, gap $\frac{7}{192}$) for balanced semiprimes $\beta = \frac{1}{2}$;
   - **Smooth even $N$ ($P^+(N) \le N^{\eta_0(\alpha_1 - 2/3)}$):** **100% of the balanced line** $\alpha_1 \in (0, 1)$ (gap $= 0$).
5. **Remark 1.5 (Siegel–Walfisz extension and $N \equiv 2 \pmod 8$ counterexample).** Proposition 4.1 and the upper range of Theorem 2 extend (with error $O_{\varepsilon, A}(N L^{-A})$) to divisor-bounded `(A2)` sequences $\beta_1$ supported on $(b_1, N) = 1$. Without $(b_1, N) = 1$, taking $\alpha(a_1) = \chi_4(a_1)$ and $\beta_1(b_1) = \chi_4(b_1/2)\mathbf{1}_{2 \mid b_1}$ for $N \equiv 2 \pmod 8$ creates a constant-sign bias $\alpha(a_1)\beta_1(b_1) = \chi_4(N/2) = +1$ whenever $8 \mid a_2$, refuting the unrestricted statement by $\Omega(N)$.
6. **Section 5 (Sharpness and quantitative barriers).** Every peer-reviewed dispersion, spectral, and trilinear Kloosterman engine has strictly positive excess at the balanced four-factor configuration $(1/4)^4$ even under the Ramanujan–Petersson limit $\Theta = 0$; on $[\frac{2}{3}, \frac{71}{96}] \times \{\frac{1}{2}\}$, Bombieri–Vinogradov hits its $Q = N^{1/2}$ wall, Selberg–Hooley stops at $\frac{2}{3}$, direct `BC-TI×TI` caps at $\frac{10}{19}$, and `BFI86` §13 + `ABL21` hits the exact Kim–Sarnak tie $\frac{7}{32} + 3 \cdot \frac{25}{96} = 1$.

## Status

| Category | Statement / Component | Where / Lean declarations |
|---|---|---|
| **Lean-certified** | Prop. 2.1(1) $k$-step smooth spectral large sieve recursion invariants & $(7/25)^{j-1}$ geometric contraction | `BalancedWall.prop21_rec_invariants`, `Theta_eq_two_thetaKS` |
| **Lean-certified** | Theorem 2 four-rung 1D balanced-wall ladder (`89/96`, `137/144`, `185/192`, `1` Smooth-$N$) + direct Prop. 2.1(2) Smooth-$N$ certification | `BalancedWall.bfi13_balanced_xmax_sq`, `bfi13_balanced_threshold_iff`, `bfi13_balanced_cutoff_eq_zero`, `balanced_ladder_all_even`, `balanced_ladder_composite_third`, `balanced_ladder_semiprime_half`, `balanced_ladder_smooth`, `na_abl23_plus_smooth_balanced` |
| **Lean-certified** | Section 5.2 1D balanced-wall obstructions (`BC-TI×TI` `10/19` cap & `+2/15` deficit, CS+Weil `1/18` gap, Kim–Sarnak tie `1`) | `BalancedWall.bc_tixti_cap_half`, `bc_tixti_deficit_on_gap`, `ks_tie_all_even`, `ks_tie_general`, `cs_weil_gap_half` |
| **Lean-certified** | Prop. 2.2(5) upgraded `NA-BFI Thm 5*` balanced corner `99/284 < 3/8`, strict saving above `99/284`, and `q + 2r < 1` counterexample (`+3/50`) | `BalancedWall.naBfi5_corner_99_284`, `naBfi5_corner_strict_saving`, `naBfi5_counterexample_q_add_2r_ge_1` |
| **Lean-certified** | Section 5.1 parametric `(1/4)^4` barrier inequalities across all $0 < \delta \le 1/100$ and $0 \le \Theta \le 7/32$ (including `17/80 + 7/10*δ > 0`) | `BalancedWall.quarter_power_four_barrier`, `bc_quarter_barrier_pos` |
| **Lean-certified** | Prop. 2.3 exact $N_0$-independent Hecke–Kuznetsov cancellation and full `Lemma 18.7` $d_0^{-7/64}$-contraction | `BalancedWall.prop23_n0_cancellation`, `prop23_ks_factor_eq`, `prop23_lemma18_7_cancellation`, `prop23_lemma18_7_d0_contraction` |
| **Lean-certified** | Remark 1.5 counterexample for $N \equiv 2 \pmod 8$: constant-sign `+1` bias on `8 ∣ a₂`, exact periodic `(A2)` cancellation of $\beta_1$, and `(b₁, N) = 1 ⇒ g₂ = 1` | `ParityCounterexample.chi4_eq_of_mod_eq`, `chi4_periodic`, `chi4_add_two`, `chi4_mul`, `remark15_bias_eq_one`, `remark15_product_nonneg_on_eight_dvd`, `remark15_beta1_even_mod_zero`, `remark15_beta1_odd_period_involution`, `remark15_beta1_odd_block_sum_zero`, `remark15_coprime_forces_g2_eq_one`, `remark15_coprime_eliminates_counterexample` |
| **Written proof only** | Analytic spectral, dispersion, and sieve proofs of Propositions 2.1–2.3, Lemma 2.4, Theorem 1, Corollary 1.2, Proposition 4.1, and Theorem 2 | `paper/smooth_shifted_liouville_bilinear.pdf` §§2–4 (exact rational & continuum interval-arithmetic arithmetic checks also replayed in `checks/verify_smooth_shifted_bilinear.py`) |
| **Black-box published inputs** | Deshouillers–Iwaniec (1982), Bombieri–Friedlander–Iwaniec (1986, excluding BFI II Lemma 2), Kim–Sarnak (2003), Blomer–Harcos–Michel (2007), Iwaniec (2002), Atkin–Lehner (1970), Deligne (1974), Shiu (1980), Bettin–Chandee (2018), Assing–Blomer–Li (2021), Maynard I & III (2025), Bombieri–Vinogradov (1965), Weil (1948), Hooley (1957), Estermann (1961) | `paper/smooth_shifted_liouville_bilinear.pdf` Table 2 and bibliography |
| **Open / not proved** | Binary Goldbach; any $o(N (\log N)^2)$ bound on $Q(U_0, V_0; N)$ for general unfactorable even $N$ (such as $N = 2p$); beating $\delta^3 N (\log N)^2$ past the $(1/4)^4$ barrier; shrinking $[\frac{2}{3}, \frac{71}{96}] \times \{\frac{1}{2}\}$ for all even $N$ | `paper/smooth_shifted_liouville_bilinear.pdf` §§5–6 |

## Layout

- `paper/`: `smooth_shifted_liouville_bilinear.tex` and the compiled `smooth_shifted_liouville_bilinear.pdf` (25 pages).
- `lean/`: Lean 4.32.1 + Mathlib v4.32.1 project (`SmoothShiftedBilinear.lean`, `SmoothShiftedBilinear/BalancedWall.lean`, `SmoothShiftedBilinear/ParityCounterexample.lean`, `Audit.lean`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `SHA256SUMS`).
- `checks/`: standalone pure-stdlib checker `verify_smooth_shifted_bilinear.py` and its saved run log `out/verify_smooth_shifted_bilinear.out`.
- `VERIFICATION.md`: complete staging verification record (Lean build and axiom audit, LaTeX compile, Python replay, PII/hygiene scan, and hashes).
- `LICENSE`, `SHA256SUMS`.

## How to verify

Lean (Lean 4.32.1, Mathlib v4.32.1, pinned in `lean/lake-manifest.json`):

```sh
cd lean
lake exe cache get && lake build && lake env lean Audit.lean
```

`Audit.lean` runs `#print axioms` on all 35 declarations across `BalancedWall` and `ParityCounterexample`. Every declaration reports only a subset of `[propext, Classical.choice, Quot.sound]`, and the Lean sources contain zero `sorry`, `admit`, custom `axiom`, or `native_decide`.

Python verification suite (Python 3.10+, standard library only, ~57 s):

```sh
cd checks
python3 -I -B verify_smooth_shifted_bilinear.py
```

Paper:

```sh
cd paper
latexmk -pdf -interaction=nonstopmode smooth_shifted_liouville_bilinear.tex
```

File integrity:

```sh
shasum -a 256 -c SHA256SUMS
(cd lean && shasum -a 256 -c SHA256SUMS)
```

## Prior art and caveats

- **Bombieri–Friedlander–Iwaniec (1986) and Fouvry (1985):** BFI86 proved dispersion theorems for fixed $a = O(1)$, and Fouvry evaluated $\tau_2$ in arithmetic progressions up to $x^{1-\varepsilon}$ for fixed small $a$. Proposition 2.2 transfers BFI86 Theorems 1, 3, 4, 5*, 6, 7* to large smooth shifts $a = N$ via Proposition 2.1, sharpening the Theorem 3 slope to $-71/75$ and upgrading Theorem 5* at the balanced corner to $99/284 < 3/8$.
- **Assing–Blomer–Li (2021), Linnik (1961), Drappeau (2017), Topacogullari (2018):** ABL proved uniform Titchmarsh divisor asymptotics and Theorem 2.3 for quintilinear Kloosterman sums with arbitrary shift $a$. Theorem 2 combines ABL Theorem 2.3 and Proposition 4.1 with BFI86 §13 on the balanced line $\alpha_2 = 1/2$ of $a_1 b_1 + a_2 b_2 = N$ (complementing classical Bombieri–Vinogradov / Multiplicative Large Sieve off the balanced line).
- **Maynard I–III (2025):** Proposition 2.3 transfers Maynard I Proposition 8.3 to all $0 < |a| \le x$ without smoothness assumptions; Theorem 1 combines Maynard III Lemma 6.2 and Proposition 5.4 with the exact Linnik $k = 7$ identity and global main-term telescoping.
- **Caveats:** Theorem 1 and Corollary 1.2 require $P^+(N) \le N^{\eta_0(\delta)}$ and do not extend to general unfactorable even $N$ such as $N = 2p$. No priority claim is made beyond what was checked in the cited literature; no human specialist has screened the manuscript.

## Provenance and AI disclosure

Produced with substantial assistance from AI systems, which drafted the analytic proofs, Lean formalization, and Python verification suite. All review to date has been performed by AI systems (including an independent hostile audit against the primary published sources); no human specialist has refereed this work. The 35 Lean theorems in `lean/SmoothShiftedBilinear` are kernel-checked; the surrounding analytic proofs in `paper/` are not machine-checked.

## License

Code (`lean/`, `checks/`) is licensed under the MIT License. Text and figures (`paper/`, `README.md`, `VERIFICATION.md`) are licensed under CC BY 4.0. See `LICENSE`.
