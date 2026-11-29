# Four Obstructions to Parity-Breaking Goldbach Attacks (Companion II)

**Companion II to `goldbach-obstructions/`.** Author: Maxwell Flanagan. Draft of November 2026.

This directory extends the frozen first-generation repository `goldbach-obstructions/` (which remains unmodified) by studying four second-generation families of attacks on binary Goldbach at a prescribed large even integer $N$:

1. **Exact-odd-parity rough pair-free sets ($A_{3,z}^{\mathrm{orb}}$)** matching Bombieri–Vinogradov, Gowers $U^s$ / nilsequences, almost-all $M$, and `[GRH]` character sums while maintaining $100\%$ $\lambda\equiv -1$ and $P^-(a)\ge N^{0.08}$.
2. **Signed Ihara–Bass non-backtracking spectral lifts** on shifted-multiplication matrices $M_{u,v}=\lambda(2^k-uv)$ and $3$-tensors $T_{a,b,v}=f(2^k-abv)$.
3. **Hybrid odd-prime-exact multiplicative adversaries ($g_{P_0,\chi}$)** satisfying zero odd-prime multiplicativity defects for all $p\le P_0$, with exact $p$-adic local factors and an unconditional Bombieri–Vinogradov dichotomy up to $P_0=N^{1-\varepsilon}$.
4. **Takagi near-isometry of the Pintz–Jacobi prime-collar operator $K_{\mathrm{off}}^{(p)}$** together with `[GRH]`-conditional zero-shift adversaries $Z_\tau^{(f)}$ and $Z_\tau^{\mathrm{high}}$ preserving self-GUE, cross-$L$ independence, moments, and low zeros while spiking the Rank-2 Jacobi bilinear form at $M=N$.

Nothing here proves or disproves anything about Goldbach's conjecture. Every result delimits what a proof of binary Goldbach at a prescribed even $N$ must contain.

## Epistemic tier convention

Every statement in `paper/obstructions_ii.pdf` and in this repository carries an explicit epistemic tier:

- **Tier 0 (Elementary / Lean-certified core):** Finite-dimensional algebra, signed graph theory, $p$-adic congruence counting, and unitary block geometry, formalized and kernel-checked in `lean/` (`GoldbachObstructionsII`, Lean 4.32.1 + Mathlib v4.32.1, zero `sorry`/`admit`/`axiom`/`native_decide`, standard axioms only).
- **Tier 1 / Tier 2 (Unconditional analytic — written proof only):** Relies on published analytic inputs listed in §2 of the paper (Bombieri–Vinogradov, Siegel–Walfisz, Burgess, Vaughan/Vinogradov bilinear sums, 2D Selberg sieve, Green–Tao / Tao–Teräväinen $U^s$ and nilsequence orthogonality, Bernstein's inequality).
- **Tier 3 (`[GRH]`-conditional / empirical):** Explicitly flagged `[GRH]` (and $\mathrm{EH}_{1/2+\varepsilon}$ for Theorem D2(c)) or numerical verification on the self-contained PARI/GP $q\le 100$ zero archive (`checks/data/zeros_q100.json.gz`).

## Main statements

Numbering follows `paper/obstructions_ii.pdf`. Throughout, $N$ is a large even integer, $L=\log N$, $\mathfrak{S}(N)$ is the binary singular series, $U=\mathfrak{S}(N)N/L^2$, and $P^-(n)$ is the least prime factor of $n$.

1. **Theorem A (§3 — Exact-odd-parity rough pair-free sets $A_{3,z}^{\mathrm{orb}}$).** At roughness $\delta=0.08<\delta_{\mathrm{crit}}=0.092034\ldots$ ($z=N^{0.08}$), there exists a pair-free set $A\subset[1,N)$ with $|A|=\pi(N)$, $R(A;N)=0$, $\lambda(a)=-1$ for every $a\in A$, and $P^-(a)\ge N^{0.08}$ for all $a>a_0$ (with $c_3(\delta)=0.264301\ldots<1$) such that:
   - *(Clause 1, BV):* $A$ matches the primes in every reduced residue class to Bombieri–Vinogradov level $Q=N^{1/2}L^{-B}$, and up to $N^{1/4-\varepsilon}$ with a sharp reduced-class failure at prime moduli $\ell\in[N^{0.08},N^{1/4-\varepsilon}]$ (where $A$ has $\Theta(N/(\ell L))$ multiples of $\ell$).
   - *(Clause 2, Gowers $U^s$ and nilsequences):* For every fixed $S\ge 2$, $\max_{2\le s\le S}\|w_{A,W,b}-1\|_{U^s([N_W])}=o_S(1)$ and $\|\mathbf{1}_A-\mathbf{1}_{\mathbb{P}}\|_{U^s([N])}=o_S(1/\log N)$, with orthogonal correlation against every $(s-1)$-step nilsequence.
   - *(Clause 3, Other even centres $M\neq N$):* Unconditionally $R(A;M)=(1+o(1))R_{\mathrm{HL}}^{[1,N)}(M)$ for all but $O_{A_0}(NL^{-A_0})$ even $M\in[N/2,3N/2]$; under `[GRH]` for all but $O_\varepsilon(N^{1/2+\varepsilon})$ exceptions (via exact-background $q=1$ repair Lemma 3.2). Fixed $M\neq N$ is **not claimed**.
   - *(Clause 4, Binary quadratic forms & `[GRH]` character sums):* $R(A;N)=0$ while $r_2$ is preserved on $\mathbb{P}_3^{(\delta)}$, and smoothed character sums $D_A(\frac12+it,\chi;W_0)$ agree with $D_{\mathbb{P}}$ up to the sharp `[GRH]` zero-class boundary.
2. **Theorem B (§4 — Signed Ihara–Bass trace collapse and $g_{\mathrm{tower}}$ rank-1 saturation).**
   - *(Part 1, Tier 0, Lean):* For any bipartite graph $G_0=(\mathcal{U}\sqcup\mathcal{V},E)$ and signed $\pm 1$ matrix $M$, $(1-t^2)^{|V|}\det(I_{2|E|}-tB)=(1-t^2)^{|E|}\det(I_{|V|}-t\mathcal{A}+t^2(D_0-I_{|V|}))$ in $\mathbb{Z}[t]$.
   - *(Part 2, Tier 0, Lean):* $\operatorname{Tr}(B^2)=0$ and $\operatorname{Tr}(B^4)=2\operatorname{Tr}((MM^T)^2)-2\sum_u d_u^2-2\sum_v d_v^2+2|E|$.
   - *(Part 3, Tier 0/1):* On $K_{m,n}$ ($m,n\ge 2$), the eigenvalues of $B$ are governed by the exact quartic $(\mu^2+n-1)(\mu^2+m-1)=\sigma_i^2\mu^2$ (giving a sharp Ramanujan trichotomy), and every even trace $\operatorname{Tr}(B^{2r})\in\mathbb{Z}[m,n,T_1,\dots,T_r]$ collapses polynomially to $\operatorname{Tr}((MM^T)^j)$.
   - *(Part 4, Tier 0, Lean):* Every even-degree bipartite multigraph contraction is gauge-invariant under $M_{u,v}\mapsto\varepsilon_u\eta_v M_{u,v}$. The $2$-multiplicative tower adversary $g_{\mathrm{tower}}(m):=\lambda(2^{\lfloor\log_2 m\rfloor+1}-m)$ saturates every box $4U_0V_0\le 2^{k-1}$ and $3$-tensor $8ABV\le 2^{k-1}$ to exact rank $1$ (with sharp counterexamples when the inequalities fail).
3. **Theorem C (§5 — Hybrid odd-prime-exact multiplicative adversary $g_{P_0,\chi}$).**
   - *(Part 1, Tier 0, Lean):* For $g_{P_0,\chi}(p)=-1$ ($p\le P_0$) and $\chi(p)$ ($p>P_0$), $g_{P_0,\chi}(pa)=-g_{P_0,\chi}(a)$ has zero prime multiplicativity defects for every $p\le P_0$, obeys the exact Ramaré identity on $\mathcal{P}$-squarefree entries, factors pointwise as $\overline{\chi(u)}g_{P_0,\chi}(2^k-uv)\overline{\chi(v)}=\prod_{3\le p\le P_0}(-\overline{\chi(p)})^{v_p(2^k-uv)}$, and has exact $p$-adic local factor $\mu_p(\chi)=\frac{1-1/p+(1+\overline{\chi(p)})/p^2}{1+\overline{\chi(p)}/p}$ with universal lower bound $|\mu_p(\chi)|\ge\frac{1-1/p}{1+1/p}>0$.
   - *(Part 2a, Tier 1/2):* For sub-exponential $P_0\le\exp(\frac{\log\max(m,n)}{40\log\log N})$ and width $\min(m,n)\ge L^4(\log P_0)^7$, $M[g_{P_0,\chi}]$ has a macroscopic singular-value outlier $\sigma_1/\sqrt{mn}\ge c_0(\log P_0)^{-2}\gg(\log N)^{-5}$.
   - *(Part 2b, Tier 1/2 — Unconditional BV dichotomy to $P_0=N^{1-\varepsilon}$):* On unbalanced boxes $U_0\in[N^{1/8},N^{1/2-2\varepsilon}]$, $U_0V_0\in[\frac{1}{10}N,\frac{1}{5}N]$, $\frac{\overline{\chi_8}_{\mathcal{U}}^T(M[g_{P_0,\chi_8}]-M[\lambda])\overline{\chi_8}_{\mathcal{V}}}{mn}=\frac{2C(\chi_8)}{\log N}+o(\frac{1}{\log N})$ ($C(\chi_8)\approx 2.1131$), so either $M[\lambda]$ or $M[g_{P_0,\chi_8}]$ violates `(T1)`.
4. **Theorems D1 and D2 (§6 — Takagi near-isometry of the prime-collar operator $K_{\mathrm{off}}^{(p)}$ and `[GRH]` zero-shift collar obstruction).**
   - *(Theorem D1, Tier 0, Lean):* For every prime $p\ge 5$ with $p\nmid N$, $M^{(p)}=\frac{p}{p-1}U^T D U$ where $U$ is the $(p-1)\times(p-2)$ submatrix of a unitary $(p-1)\times(p-1)$ matrix $\tilde{U}$, so $M_0^*M_0=I_{p-2}-\overline{\mathbf{c}}\mathbf{c}^T$ with $\|\mathbf{c}\|_2^2=1-\frac{1}{(p-1)^2}$. Thus $M^{(p)}$ has exact singular values $\frac{p}{p-1}$ (multiplicity $p-3$ on $(\overline{\mathbf{c}})^\perp$) and $\frac{p}{(p-1)^2}$ (multiplicity $1$ on $\overline{\mathbf{c}}$), and $K_{\mathrm{off}}^{(p)}=M^{(p)}-M_{\mathrm{diag}}^{(p)}$ is a $(1+O(1/p))$-isometry on the codimension-$1$ hyperplane $(\overline{\mathbf{c}})^\perp$.
   - *(Theorem D2, Tier 3 `[GRH]` + empirical):* Under `[GRH]` (self-GUE unconditional), the rigid zero shifts $Z_\tau^{(f)}$ ($|\tau_\chi|\le\pi/\log N$) preserve uniform per-pair cross-$L$ independence on the Rudnick–Sarnak band, preserve moments $m=2,3,4$ to relative error $O(1/\log N)$, and (for $Z_\tau^{\mathrm{high}}$, freezing $|\gamma|<5$) preserve low zeros while spiking $\mathcal{J}_{\Lambda_{\mathrm{II}}}(N)$ at $M=N$. Under `[GRH]` + uniform $\mathrm{EH}_{1/2+\varepsilon}$, the one-sided full collar inequality $\widetilde{Z3}_{\mathrm{collar}}(\Lambda_{\mathrm{II}},\Lambda)<(\mathfrak{S}(N)-\varepsilon)N$ is equivalent to $R_\Lambda(N)>\varepsilon N$. Verified across all $1,816$ primitive PARI/GP characters for $q\le 100$ ($617$ prime-collar characters, $168,636$ distinct-modulus pairs).

## Status

| Category | Result | Lean name(s) / remark |
|---|---|---|
| **Lean-certified (Tier 0)** | Thm B (Part 1 — Signed Ihara–Bass polynomial identity in $\mathbb{Z}[X]$) | `SignedIharaBass.signed_ihara_bass_poly` |
| **Lean-certified (Tier 0)** | Thm B (Part 2 — Exact $\operatorname{Tr}(B^2)=0$, general-graph $\operatorname{Tr}(B^4)$, and $K_{m,n}$ Chebyshev matching for $r=1,2$) | `SignedIharaBass.hashimoto_trace_sq`, `hashimoto_trace_pow_four`, `chebTraceFormula_one`, `chebTraceFormula_two`, `complete_bipartite_trace_pow_four` |
| **Lean-certified (Tier 0)** | Thm B (Part 4 — Gauge invariance of Gram traces and general even-degree multigraph contractions; $g_{\mathrm{tower}}$ $2$-multiplicativity, exact rank-$1$ / trace saturation on $4U_0V_0\le 2^{k-1}$ and $8ABV\le 2^{k-1}$; $f_8$ odd-box saturation; explicit sharpness counterexamples) | `SignedIharaBass.gaugeTwist_trace_gram_pow`, `even_degree_contraction_gauge_invariant`, `gTower_two_mul`, `gTower_rank_one_box`, `gTower_box_trace_saturation`, `gTower_rank_one_3tensor`, `f8Int_rank_one_odd`, `gTower_box_sharpness_counterexample`, `gTower_3tensor_sharpness_counterexample` |
| **Lean-certified (Tier 0)** | Thm C (Part 1 — Complete multiplicativity, zero prime defects for $p\le P_0$, exact Ramaré identity, exact pointwise bilinear factorization, $p$-adic divisibility cardinality $p^{2s-r-1}(p-1)$, exact geometric-series local factor $\mu_p(\chi)$, and universal lower bound $|\mu_p(\chi)|\ge (1-1/p)/(1+1/p)$) | `HybridAdversary.gHybrid_mul`, `gHybrid_zero_defects`, `gHybrid_ramare_identity`, `gHybrid_bilinear_factorization`, `padic_divisibility_card`, `localFactor_hasSum`, `localFactor_real_rat_eq`, `localFactor_norm_lower_bound` |
| **Lean-certified (Tier 0)** | Thm D1 (Abstract unitary symmetric block identity $M_0^*M_0=I-\overline{\mathbf{c}}\mathbf{c}^T$, exact codimension-$1$ dimension and eigenspaces, abstract singular values & near-isometry, and complete concrete prime-collar theorem for $M^{(p)}, K_{\mathrm{off}}^{(p)}$ for every prime $p\ge 5$ with $p\nmid N$) | `TakagiCollar.unitary_sym_block_identities`, `orthSubspace_finrank`, `M0_gram_eigen_orth`, `M0_gram_eigen_parallel`, `collar_exact_sv_and_near_isometry`, `card_nonPrin`, `unitaryUTilde_conjTranspose_mul_self`, `collarMatrix_eq_U_transpose_D_U`, `collar_theorem_D1` |
| **Written proof only (Tier 0/1)** | Thm B (Part 3 — Real-SVD block diagonalization of the quartic and general-$r$ spectral induction for $r\ge 3$) | Written proof in §4 + numerical verification across $r\le 6$ in `checks/verify_obstructions_ii.py` (Suite 2). |
| **Written proof only (Tier 1/2)** | Thm A (Clauses 1, 2, 3a, 4a; Lemmas 3.1–3.2) and Thm C (Part 2a sub-exponential $P_0$ + Part 2b unconditional BV dichotomy to $P_0=N^{1-\varepsilon}$) | Not formalized in Lean. Uses published Inputs P1–P6 (§2) and numerical validation in Suites 1 and 3. |
| **Conditional (`[GRH]`) & empirical (Tier 3)** | Thm A (Clause 3b almost-all $M$ under `[GRH]`, Clause 4b `[GRH]` character sums) and Thm D2 (`[GRH]` cross-$L$, moments, and `[GRH]` + $\mathrm{EH}_{1/2+\varepsilon}$ minimal collar equivalence; self-GUE invariance of rigid shifts is unconditional) | Written proof in §3, §6 + numerical verification on all $1,816$ PARI/GP primitive characters ($q\le 100$) in Suites 4 and 5. |
| **Not proved** | Thm A (Clause 3b for a *fixed* $M\neq N$); asymptotic uncoupled composite-collar bound for induced $q_2^*\le Q_0$ characters without lowering $Q_0\le\sqrt{N}L^{-12}$ or invoking physical recombination | Explicitly marked as open/caveated in §3 and §6.3. |

## How to verify

**Lean** (Lean 4.32.1, Mathlib v4.32.1, pinned in `lean/lake-manifest.json`):

```
cd lean
lake exe cache get && lake build && lake env lean Audit.lean
```

`Audit.lean` runs `#check` and `#print axioms` on all 32 headline declarations across the three modules. Every declaration reports strictly `[propext, Classical.choice, Quot.sound]`. The sources contain no `sorry`, `admit`, `axiom` declaration, or `native_decide`.

**Paper:**

```
cd paper
latexmk -pdf -interaction=nonstopmode obstructions_ii.tex
```

**Python verification suite** (self-contained; requires only Python 3 + `numpy`, loading the bundled compact zero archive `checks/data/zeros_q100.json.gz`):

```
cd checks
python3 -I -B -W error verify_obstructions_ii.py
```

The saved replay output is in `checks/out/verify_obstructions_ii.out`. `VERIFICATION.md` records the full staging replay. `SHA256SUMS` covers every shipped file.

## Layout

- `paper/`: Self-contained LaTeX source (`obstructions_ii.tex`) and compiled manuscript (`obstructions_ii.pdf`).
- `lean/`: Lake project (`GoldbachObstructionsII`) with `GoldbachObstructionsII/{SignedIharaBass,HybridAdversary,TakagiCollar}.lean`, library root `GoldbachObstructionsII.lean`, `Audit.lean`, toolchain/manifest pins, and `lean/SHA256SUMS`.
- `checks/`:
  - `verify_obstructions_ii.py`: 5-suite numerical verification script covering Theorem A (Suite 1), Theorem B (Suite 2), Theorem C including Part 2b BV dichotomy (Suite 3), Theorem D1 across all 22 primes $5\le p\le 89$ (Suite 4), and Theorem D2 across all $1,816$ PARI/GP primitive characters for $q\le 100$ (Suite 5).
  - `data/zeros_q100.json.gz`: Compact self-contained PARI/GP Dirichlet $L$-function zero archive ($q\le 100$, $0<\gamma\le 50$, $1,816$ primitive characters; $836,830$ bytes).
  - `out/verify_obstructions_ii.out`: Recorded execution output (all 5 suites PASS, exit code 0).
  - `requirements.txt`: Python dependency (`numpy`).
- `LICENSE`, `README.md`, `VERIFICATION.md`, `SHA256SUMS`.

## Prior art (caveats)

As in `goldbach-obstructions/`, "not found" means not found in the sources consulted and is not a novelty claim; no human specialist has refereed or screened this work.

- **Theorem A:** Three-prime parity models, random thinning, and Green–Tao / Tao–Teräväinen $U^s$-orthogonality are individually classical. The consolidation here constructs a single $\{0,1\}$ pair-free set of exact size $\pi(N)$ with $\lambda\equiv -1$ everywhere and fixed-power roughness $N^{0.08}$, together with $\delta_{\mathrm{crit}}=0.092034$, the exact-background $q=1$ repair Lemma 3.2, and the sharp `[GRH]` zero-class boundary.
- **Theorem B:** Unsigned and weighted/signed Ihara–Bass identities (Ihara, Hashimoto, Bass, Kotani–Sunada) are classical in spectral graph theory. The application here specializes to complete bipartite $\pm 1$ matrices $M$ to collapse $\operatorname{Tr}(B^{2r})$ polynomially into $\operatorname{Tr}((MM^T)^j)$ and pairs it with $g_{\mathrm{tower}}$ saturation on $4U_0V_0\le 2^{k-1}$ and $8ABV\le 2^{k-1}$.
- **Theorem C:** Pretentious modifications of Dirichlet characters on small primes are standard; applying $g_{P_0,\chi}$ to $M_{u,v}=f(2^k-uv)$ yields exact $O(1/p^2)$ local factors and an unconditional BV dichotomy up to $P_0=N^{1-\varepsilon}$.
- **Theorems D1–D2:** Takagi factorization of complex symmetric matrices, Gauss-sum orthogonality, and Rudnick–Sarnak zero-correlation techniques are classical. Their assembly establishes the exact codimension-$1$ near-isometry of the Pintz–Jacobi prime-collar operator $K_{\mathrm{off}}^{(p)}$ and quantifies the zero-shift obstruction $Z_\tau^{(f)}$, $Z_\tau^{\mathrm{high}}$.

## Provenance and AI disclosure

Produced with substantial assistance from AI systems, which proposed constructions and drafted proofs, Lean formalizations, LaTeX text, and numerical checkers. All review to date is by AI systems; no human specialist has refereed this work. The Lean statements in `lean/Audit.lean` are kernel-checked; the written analytic proofs (Tiers 1–3) are not.

## License

Code (Lean, Python) is MIT. Text and figures are CC BY 4.0. See `LICENSE`.
