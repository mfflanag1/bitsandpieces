# Lean statements, part 2: general results for "When does the leximin core allocation pay every richer group its worth?"

Paper: `paper/manuscript.tex`; line numbers below refer to that file. Lean 4.32.1 + Mathlib,
library `ExactGamesLeximin`, directory `ExactGamesLeximin/ExactGames/Skel/`, namespace
`ExactGames.Skel` (main theorems in `ExactGames.Skel.Main`, sanity checks in
`ExactGames.Skel.Sanity`). The earlier certified modules (`Basic`, `Staged`, `Rational`,
`Examples`, `Appendix`) are described in `STATEMENTS_EARLIER.md`.

## Layout

| File | Role |
|---|---|
| `Defs.lean` | definitions only, no proofs |
| `L01_…` – `L111_…` | one lemma per file, each proved |
| `AllLemmas.lean` | imports every lemma file |
| `Main.lean` | the main theorems, assembled from the lemmas |
| `Sanity.lean` | the general families equal the certified examples at the corner parameters; `SplitHyp` is satisfiable |

* `lake build` builds everything. Axioms: `lake env lean Audit.lean`; the output is in
  `BUILD_AND_AXIOMS.txt`. No `sorry`, `admit`, `native_decide` or new axioms.
* Groups (column "Group" below): `common`, `lex`, `lm`, `fam1`, `fam2`, `fam3`, `famA` and
  `famB` are independent after `common`; `sec5` and `sec7` need `lex`.

**Conventions.**
* Players are `Fin n`. In a family, player `i` is identified by `i.val`, with the order given
  in each family section of `Defs.lean`:
  * F1: paper `1..m` ↦ `0..m-1`, `r ↦ m`;
  * F2: `p₁, p₂ ↦ 0, 1`; `Q ↦ [2, m)`; `a, b ↦ m, m+1`; `K ↦ [m+2, m+h)`;
  * F3: `p₁, p₂, p₃ ↦ 0, 1, 2`; `Q ↦ [3, m)`; `H ↦ [m, m+h)`, with `r₁ = m` and `r_h = m+h-1`;
  * FA: `x ↦ [0, p)`, `y ↦ [p, p+q)`, `f, g ↦ p+q, p+q+1`;
  * FB: `a ↦ 0`, `y ↦ [1, q]`, `f, g ↦ q+1, q+2`.
* `cf n K` is the coalition of the players with index in `K ⊆ ℕ`.
* Generators are functions `ℕ → ℝ` of the index, written as sums of indicator terms that
  transcribe the paper's formulas.
* The game is `envOf G` (Lemma 3.1's lower envelope) over a finite index type. F2, F3 and FA use
  `Fin k ⊕ Fin n`: for each player `j` the generator `w^j`/`q^j`/`A₃^j`/`A₄^j` when `j` is in the
  right block, and **a duplicate of `φ`** (or `A₀`) otherwise. Duplicates do not change the
  envelope.
* `IsLmin`, `staged`, `Core`, `IsCut`, `ExactPartition`, `SlackCutRealized` and
  `TightSplitRealized` are the existing definitions.

## Definitions (`Defs.lean`)

| Lean | Paper |
|---|---|
| `envOf` | lower envelope, Lemma 3.1 (l. 406–424) |
| `cf` | coalition by index set (device) |
| `InTangent v φ d` | `d ∈ 𝒟`, the tangent cone (l. 477–485) |
| `shift φ i j ε` | `φ + ε(e_i - e_j)` (proof device for the egalitarian core property) |
| `load T λ i` | load `Σ_k λ_k [i ∈ T_k]` (l. 506–509, 720–726, 765–768) |
| `SplitHyp v φ L P Q f g` | Section 7 standing assumptions (l. 1026–1030) plus the Section 2 standing assumption (l. 269–270) |
| `nuPair P Q f g T d`, `InDL`, `extL` | `⟨ν^T, d⟩`, `𝒟_L`, and the extension `d_f = -d(P)`, `d_g = -d(Q)` (l. 1059–1074) |
| `topSum x k`, `LorenzDominates y x` | sum of the `k` largest coordinates; Lorenz domination (l. 225–227) |
| `LlerenaMauriLorenz` | **Theorem 2.2** (l. 229–233), Lorenz half, as a named hypothesis |
| `IsEPGame` | exact partition game, Definition 2.1 (l. 219–223) |
| `mmin` | `m_min(h)`, (`eq:staircase`) (l. 277–286) |
| `F1.*` | Proposition 6.1's game, `g¹…g⁴`, `φ` (l. 868–874) |
| `F2.*` | Proposition 6.2's `ρ, D, u, z, w^k, φ, q^j` (l. 906–916); `F2.third` = `{p₁,a,b} ∪ K∖{k}` |
| `F3.*` | Proposition 6.3's `𝖺, 𝖻, 𝖼, φ, q^j` (l. 963–974) |
| `FA.*` | Proposition 7.5's `Π, Σ, Σ', A₀…A₄^j` (l. 1163–1177) |
| `FB.*` | Proposition 7.6's `B₀…B₃` (l. 1207–1215) |

## Main theorems (`Main.lean`)

| Lean (`ExactGames.Skel.Main.`) | Paper | Lines | Status |
|---|---|---|---|
| `lemma_2_3`, `lemma_2_3_iff` | Lemma 2.3 (both assertions), from `hLM : LlerenaMauriLorenz` | 235–251 | proved |
| `not_ep_of_slack_cut` | consequence of Lemma 2.3 used in the proof of Cor. 2.6 | 1015–1017 | proved |
| `cor_2_6_five` | Cor. 2.6, five-player part: `ex27` and `fam1m4` are not exact partition games (given `hLM`) | 381–388, 1011–1018 | proved |
| `cor_2_6_small`, `cor_2_6_small_lorenz` | Cor. 2.6, `n ≤ 4`: every cut of `Lmin` tight; hence EP game, and (given `hLM`) Lorenz domination | 381–388, 1011–1015 | proved (Dutta–Ray part not stated) |
| `lemma_4_1` | Lemma 4.1 | 487–502 | proved |
| `cor_4_4` | Cor. 4.4 | 617–627 | proved |
| `lemma_5_1` | Lemma 5.1 | 720–741 | proved |
| `prop_5_2` | Prop. 5.2 | 743–761 | proved |
| `lemma_5_3` | Lemma 5.3 | 765–787 | proved |
| `prop_5_5_h2` | Prop. 5.5 **for `|H| = 2` only** | 838–845 | proved, partial (new proof) |
| `prop_6_1`, `realized_6_1` | Prop. 6.1, all `m ≥ 4` | 858–894 | proved |
| `prop_6_2`, `realized_6_2` | Prop. 6.2, all `m ≥ 2, h ≥ 4` | 896–948 | proved |
| `prop_6_3`, `realized_6_3` | Prop. 6.3, all `m ≥ 3, h ≥ 2` | 952–995 | proved |
| `theorem_2_4_if` | Thm 2.4 "if", all pairs, integer-valued and indecomposable | 274–294, 1001–1009 | proved |
| `theorem_2_4_only_if`, `theorem_2_4` | Thm 2.4 "only if" / iff, **all pairs except `(m,h) = (2,3)`** | 274–294, 1001–1009 | proved, partial |
| `lemma_7_3` | Lemma 7.3 (i)–(iv) (with `φ_f > 0` in (iii)) | 1075–1101 | proved |
| `prop_7_4` | Prop. 7.4 (both halves) | 1104–1152 | proved |
| `prop_7_5`, `split_realized_A` | Prop. 7.5, all `p, q ≥ 2` | 1155–1199 | proved |
| `prop_7_6`, `split_realized_B`, `split_realized_B'` | Prop. 7.6, all `q ≥ 3`, and its mirror | 1201–1236 | proved |
| `theorem_2_5_only_if`, `theorem_2_5` | Thm 2.5 (iff), complete | 296–308, 1238–1248 | proved |

## Lemmas

| File | Lemma | Group | Paper step |
|---|---|---|---|
| L01 | `envOf_spec` | common | Lemma 3.1 (l. 406–424), the two defining facts of the lower envelope: `v(S) ≤ G_j(S)` for every `j`, and the minimum is attained. |
| L02 | `envOf_core_exact` | common | Lemma 3.1: with a common total `τ`, every generator lies in `Core(v)` and `v` is exact. |
| L03 | `envOf_zero_int` | common | Lemma 3.1: zero-normalized if the generators are nonnegative and every coordinate vanishes in one of them; integer-valued if the generators are integral. |
| L04 | `envOf_bounds` | common | Lemma 3.1 and the identity after it (l. 422–424): a lower bound on every `G_j(S)` bounds `v(S)` and `x(S)` from below for core `x`; an upper bound on every `G_j(S)` bounds `x(S)` from above, since `v(N∖S) = v(N) - max_j G_j(S)`. |
| L05 | `cf_facts` | common | Sums and cardinalities over `cf n K` (the players with index in `K`) when every index in `K` is a player. |
| L06 | `cf_set_facts` | common | Set algebra of `cf`. |
| L07 | `sum_pin` | common | If `x ≥ f` on `S` and `x(S) ≤ f(S)` then `x = f` on `S` (used in every leximin stage of Sections 6–7). |
| L08 | `stagedHyp_of_floor` | common | The hypothesis of Lemma 3.3 (l. 447–454) when every core allocation that is `≥ c` everywhere equals `ψ`, and `ψ ≥ c` (used for Propositions 6.1, 7.5, 7.6: 'Let `x ∈ core(v)` with `x ≥ 1_N` … Hence `x = φ`'). |
| L09 | `indec_of_anchor` | common | Indecomposability (l. 852–856): it suffices that every part of a decomposition containing an anchor player contains everybody. |
| L10 | `link_ext` | common | l. 852–856: in a zero-normalized game, a player `j` lies in the same part as a coalition `T` contained in one part whenever `v(T ∪ {j}) > v(T)`. |
| L11 | `link_pair` | common | l. 853–854: two players with positive pair worth lie in the same part. |
| L12 | `theta_lt_of_raise` | lex | Leximin comparison (the step used in Lemmas 3.3 and 4.1): if `x` raises the coordinate `c` above `φ_c` and every changed coordinate of `x` is at least `x_c`, then `θ(φ) <_lex θ(x)`. |
| L13 | `exists_small_t` | lex | Finitely many strict inequalities survive a small step: some `t > 0` has `t b_k ≤ a_k` whenever `a_k > 0`. |
| L14 | `tangent_core` | lex | Section 4 (l. 477–485): since the core is a polytope, `φ + t d ∈ Core(v)` for every `d` in the tangent cone and all small `t > 0`. |
| L15 | `choose_c` | lex | Proof of Lemma 4.1 (l. 492–502): choose, in the poorest stratum `B` on which `d` does not vanish, a player with the smallest (positive) `d`. |
| L16 | `no_improve` | lex | **Lemma 4.1** (no improving direction below a cut, l. 487–502). |
| L17 | `coreDiff_tangent` | lex | Section 4 (l. 483–485): `z - φ` lies in the tangent cone for every `z ∈ Core(v)`. |
| L18 | `transfer_mem_core` | lex | Egalitarian core property, first step: moving `ε` from `j` to `i` keeps a core allocation in the core when every coalition containing `j` but not `i` has slack at least `ε`. |
| L19 | `transfer_theta` | lex | Egalitarian core property, second step: a small transfer from a richer to a poorer player raises `θ` lexicographically. |
| L20 | `lmin_transfer` | lex | The egalitarian core property (l. 709–719, Arin–Iñarra): if `φ_i < φ_j` at `φ = Lmin(v)`, some `φ`-tight coalition contains `j` and not `i`. (The paper derives it from Lemma 4.2; this direct proof needs no LP duality.) |
| L21 | `exists_neg_on_L` | lex | (`eq:3b`) (l. 591–596), first half: a core allocation that pays `H` less than `φ` does pays some player of `L` less than `φ`. |
| L22 | `cor_m1` | lex | **Corollary 4.4** (l. 617–627): a slack cut of `φ = Lmin(v)` has at least two players in `L`. (Zero-normalization is not needed.) |
| L23 | `sacrifice_budget` | sec5 | **Lemma 5.1** (sacrifice budget, l. 720–741), for a cut `(L, {r})`: weights `λ_i ≥ 0` on `φ`-tight coalitions `{r} ∪ Q_i`, `Q_i ⊆ L`, with loads `c_j ≤ 1` on `L` satisfy `γ(Λ - 1) ≤ Σ_{j∈L} (1 - c_j) φ_j`, `γ = φ_r`, `Λ = Σ λ_i`. (Stated for any `φ ∈ Core(v)`; the paper's `φ = Lmin(v)` is not used.) |
| L24 | `overload` | sec5 | **Lemma 5.3** (overload, l. 765–787). Weights on `x`-tight coalitions with load `2` at `d ∈ H`, `1` on `H ∖ {d}` and `c_i ∈ [0,1]` off `H` give `x_d ≤ Σ_{i∉H} (1 - c_i) x_i`. (The paper's 'proper' and `H ≠ N` are not needed and dropped.) |
| L25 | `h1_setup` | sec5 | Section 5.1 (l. 707–711): facts at a cut `(L, {r})`. |
| L26 | `h1_witness` | sec5 | Proof of Lemma 5.1 (l. 734–741): `z ∈ Core(v)` with `z_r = 0`, so `z(L) = v(N) = γ + φ(L)`. |
| L27 | `protector` | sec5 | (`eq:protector`) (l. 711–719): for every `i ∈ L` a `φ`-tight coalition `T_i = {r} ∪ Q_i` with `∅ ≠ Q_i ⊆ L ∖ {i}`. (Derived from `lmin_transfer`, not from Lemma 4.2.) |
| L28 | `h1_small` | sec5 | Proof of Proposition 5.2 (l. 747–751), `m = 1` and `m = 2`. |
| L29 | `h1_three_single` | sec5 | Proof of Proposition 5.2, `m = 3`, first case (l. 753–758): some `Q_i` is a singleton `{j}`; weights `1` on `T_i = {r, j}` and on `T_j = {r} ∪ Q_j`. |
| L30 | `h1_three_full` | sec5 | Proof of Proposition 5.2, `m = 3`, second case (l. 758–760): `Q_i = L ∖ {i}` for all three `i`; weight `1/2` on each. |
| L31 | `h1_three` | sec5 | Proof of Proposition 5.2, `m = 3` (l. 753–760). |
| L32 | `prop_h1` | sec5 | **Proposition 5.2** (l. 743–761): if `(L, {r})` is a cut of `φ = Lmin(v)`, then `\|L\| ≥ 4`. |
| L33 | `m2h2_bound` | sec5 | Proposition 5.5 for `\|H\| = 2` (new elementary proof, replacing Lemma 5.4 in this case): with `Δ = z - φ`, `Δ_a < 0`, `z(H) < φ(H)`, a `φ`-tight coalition through `j ∈ H = {f, g}` that omits `b` has trace `{j}`, hence `Δ(T) ≤ Δ_j`. |
| L34 | `prop_m2_h2` | sec5 | **Proposition 5.5** (l. 838–845) for `\|H\| = 2`: a cut with `\|L\| = \|H\| = 2` is tight. (Elementary proof: `exists_neg_on_L`, `lmin_transfer` and `m2h2_bound` replace the transport theorem; no zero-normalization needed.) |
| L35 | `crossing_budget_ne` | sec7 | Lemma 3.2 (l. 426–445) for a nonempty intersection, without the hypothesis `v(∅) = 0` of `crossing_budget`. |
| L36 | `split_basic` | sec7 | Section 7 setup (l. 1026–1040, 1104–1107): `f, g ∉ L`, `{f, g} = Lᶜ`, `0 ≤ φ_i < φ_f, φ_g` on `L`, and `{f}`, `{g}`, `{f, g}` are not `φ`-tight. |
| L37 | `splitHyp_swap` | sec7 | The symmetry `(P, f) ↔ (Q, g)` used in Propositions 7.1, 7.4 and Theorem 2.5 ('the case `p = 0` is symmetric', 'by symmetry'). |
| L38 | `split_pq1` | sec7 | **Proposition 7.1** (l. 1032–1039) at a tight split: `p ≥ 1` and `q ≥ 1`. |
| L39 | `ext_tangent` | sec7 | l. 1073–1074: `d ∈ 𝒟_L` iff its extension `d_f = -d(P)`, `d_g = -d(Q)` lies in the tangent cone; the identity `x(T) = ⟨ν^T, d⟩` of the extension. |
| L40 | `improve_i` | sec7 | **Lemma 7.3 (i)** (l. 1075–1091): if `d ∈ 𝒟_L` and `d ≥ 0` then `d = 0` (on `L`). |
| L41 | `improve_ii` | sec7 | **Lemma 7.3 (ii)** (l. 1077–1082, 1092–1093): for every nonempty `A ⊆ L` some proper `φ`-tight `T` has `\|T ∩ A\| < [f ∈ T]\|P ∩ A\| + [g ∈ T]\|Q ∩ A\|` (`eq:istar`). |
| L42 | `normal_identity` | sec7 | (`eq:normal`) (l. 1059–1069), with Lemma 7.2 (rigidity): for `z ∈ Core(v)`, `z(T) - φ(T) = ⟨ν^T, z_L - φ_L⟩`. |
| L43 | `improve_iii` | sec7 | **Lemma 7.3 (iii)** (l. 1083–1084, 1094–1096): some `d^f ∈ 𝒟_L` has `d^f(P) = φ_f (> 0)`. |
| L44 | `improve_iv` | sec7 | **Lemma 7.3 (iv)** (l. 1085–1086, 1096–1100): a `φ`-tight `T ⊇ H` with `T ∩ P = ∅` leaves at least two players of `Q` outside. |
| L45 | `g1_step1` | sec7 | Proof of Proposition 7.4, Step 1 (l. 1113–1118): with `P = {a}` and `q ≤ 2`, there is a `φ`-tight `T = R ∪ {f}`, `∅ ≠ R ⊆ Q`. |
| L46 | `g1_step2` | sec7 | Proof of Proposition 7.4, Step 2 (l. 1120–1124): for `T = R ∪ {f}`, `⟨ν^T, d⟩ ≥ 0` reads `Σ_{j∈R} d_j ≥ d_a > 0`, so `d_b > 0` for some `b ∈ R`. |
| L47 | `g1_q2_f` | sec7 | Proof of Proposition 7.4, case `q = 2`, `T' ∩ H = {f}` (l. 1135–1138): `⟨ν^{T'}, d⟩ = [c ∈ T'] d_c - d_a < 0`. |
| L48 | `g1_q2_g` | sec7 | Proof of Proposition 7.4, case `q = 2`, `T' ∩ H = {g}` (l. 1139–1141): `T' = {c, g}` and `⟨ν^{T'}, d⟩ = -d_b < 0`. |
| L49 | `g1_q2_fg` | sec7 | Proof of Proposition 7.4, case `q = 2`, `T' ⊇ H` (l. 1142–1149). |
| L50 | `g1_q2` | sec7 | Proof of Proposition 7.4, case `q = 2` (l. 1128–1151): `Lemma 7.3(ii)` with `A = {a, b}` and the four possibilities for `T' ∩ H`. |
| L51 | `prop_g1` | sec7 | **Proposition 7.4** (l. 1104–1152): if `p = 1` then `q ≥ 3`. |
| L52 | `sum_theta` | lm | The entries of `θ(x)` sum to `x(N)`. |
| L53 | `bottom_of_lorenz` | lm | Proof of Lemma 2.3 (l. 241–246): 'Since `x(N) = y(N)`, for every `k` the sum of the `k` smallest coordinates of `x` is at least that of `y`, with one inequality strict.' |
| L54 | `lex_of_prefix` | lm | Proof of Lemma 2.3 (l. 246–249): 'Let `k` be the first index with `θ_k(x) ≠ θ_k(y)`. The sums of the first `k-1` entries agree, so `θ_k(x) > θ_k(y)`.' |
| L55 | `lemma_ep` | lm | **Lemma 2.3**, first assertion (l. 235–251), from Theorem 2.2 as the hypothesis `hLM`: a core allocation with the exact partition property is `Lmin(v)`. |
| L56 | `ep_game_iff` | lm | **Lemma 2.3**, second assertion (l. 238–239): `v` is an exact partition game iff every cut of `Lmin(v)` is tight. |
| L57 | `F1_total` | fam1 | Proposition 6.1 (l. 868–873): the four generators have total `2m - 2`. |
| L58 | `F1_basic` | fam1 | Proposition 6.1 (l. 872–873): the generators are nonnegative and integral, and every coordinate vanishes in one of them. |
| L59 | `F1_core` | fam1 | Proposition 6.1: Lemma 3.1 applies (exact, zero-normalized, integer-valued, generators in the core). |
| L60 | `F1_pair_lb` | fam1 | Proposition 6.1, Leximin (l. 876): `v({3, r}) = v({4, r}) = m - 1` (lower bounds; paper players `3, 4, r` are indices `2, 3, m`). |
| L61 | `F1_floor` | fam1 | Proposition 6.1, Leximin (l. 876–882): every `x ∈ Core(v)` with `x ≥ 1_N` equals `φ`. |
| L62 | `F1_lmin` | fam1 | **Proposition 6.1**: `Lmin(v) = 1_{1..m} + (m-2) e_r` (via Lemma 3.3 at both strata, l. 881–882). |
| L63 | `F1_cut` | fam1 | Proposition 6.1 (l. 863–865, 882–883): `({1..m}, {r})` is a cut of `φ`, and it is slack (`v({r}) = 0 < m - 2`). |
| L64 | `F1_links` | fam1 | Proposition 6.1, Indecomposability (l. 884–892), paper players shifted by one: `v({1,4}), v({2,4}), v({3,4}) = 1`, `v({4,r}) = m - 1`, `v({4,5}) = min(m-4, 2) > 0` (`m ≥ 5`), `v(T) = 7 < 8 = v(T ∪ {6})` for `T = {3,4,5,r}` (`m = 6`), and `v({4,5}) = 2 < 3 = v({4,5,j})` (`m ≥ 7`, `j ≥ 6`). |
| L65 | `F1_indec` | fam1 | **Proposition 6.1**: `v` is indecomposable (l. 884–892). |
| L66 | `F2_total_uz` | fam2 | Proposition 6.2 (l. 913–916): `u` and `z` have total `D(m + 2h)`. |
| L67 | `F2_total_wpq` | fam2 | Proposition 6.2 (l. 913–916): `w^κ` (`κ ∈ K`), `φ` and `q^j` (`j ∈ Q`) have total `D(m + 2h)`. |
| L68 | `F2_basic` | fam2 | Proposition 6.2 (l. 913–917): nonnegative integral generators; every coordinate vanishes in one of them (`p₁` in `u`; `p₂, a, b` in `z`; `k` in `w^k`; `j` in `q^j`). |
| L69 | `F2_core` | fam2 | Proposition 6.2: Lemma 3.1 applies. |
| L70 | `F2_p2_ub` | fam2 | Proposition 6.2 (l. 918): `max_g g_{p₂} = D` (upper bound). |
| L71 | `F2_Hminus_lb` | fam2 | Proposition 6.2 (l. 919, 926–928): `v(H ∖ {a}) = v(H ∖ {b}) = 2D(h-1)` (lower bounds; `H ∖ {a} = {b} ∪ K`). |
| L72 | `F2_third_lb_w` | fam2 | Proposition 6.2 (l. 920, 922–925): the rows `w^{κ'}` on `{p₁, a, b} ∪ (K ∖ {κ})`: `≥ D(2h-1)` (larger by `3D` if `κ' = κ`, by `ρ(ρ-2)` otherwise). |
| L73 | `F2_third_lb_rest` | fam2 | Proposition 6.2 (l. 920, 922–925): rows `u, z, φ, q^j` on `{p₁, a, b} ∪ (K ∖ {κ})`: `φ` gives exactly `D(2h-1)`, `u` is larger by `ρ - 1`, `z` by `(ρ-1)(ρ-2)`, `q^j` by `D`. |
| L74 | `F2_third_lb` | fam2 | Proposition 6.2 (l. 920): `v({p₁, a, b} ∪ (K ∖ {κ})) ≥ D(2h-1)` for every generator. |
| L75 | `F2_H_val` | fam2 | Proposition 6.2 (l. 921–922): `v(H) = 2D(h-1)`, attained at `z` (lower bound for every row, equality at `z`). |
| L76 | `F2_alg` | fam2 | Proposition 6.2, Leximin (l. 929–942), the algebra: with `y = x - D`, `E = y(Q)`, `t = y(K)`: `t + ρE ≤ ρD` and `y_{p₁} + E ≤ t - ρD ≤ -ρE` force `y_{p₁} = E = 0`. |
| L77 | `F2_third_sum` | fam2 | Proposition 6.2, Leximin (l. 936–938): 'Summing the latter over `k` …': `Σ_{κ∈K} x({p₁,a,b} ∪ K∖{κ}) = ρ(x_{p₁} + x_a + x_b + x(K)) - x(K)`. |
| L78 | `F2_stage1` | fam2 | Proposition 6.2, Leximin (l. 929–942), stage 1: a core allocation with `x ≥ D 1_N` has `x = D` on `P`. |
| L79 | `F2_stage2` | fam2 | Proposition 6.2, Leximin (l. 942–943), stage 2: if `x = D` on `P` and `x ≥ 2D` on `H`, then `x(H) = 2Dh` forces `x = 2D` on `H`. |
| L80 | `F2_lmin` | fam2 | **Proposition 6.2**: `Lmin(v) = D 1_P + 2D 1_H` (Lemma 3.3 with levels `D < 2D`, l. 943). |
| L81 | `F2_cut` | fam2 | Proposition 6.2 (l. 902–905): `(P, H)` is a cut of `φ`, `v(H) = 2D(h-1) < 2Dh = φ(H)`. |
| L82 | `F2_pair_lb` | fam2 | Proposition 6.2, Indecomposability (l. 945–947): `v({p₁, i}) ≥ D` for every other player `i`. |
| L83 | `F2_indec` | fam2 | **Proposition 6.2**: `v` is indecomposable (`p₁` has positive pair worth with everybody). |
| L84 | `F3_total_abc` | fam3 | Proposition 6.3 (l. 972–973): `𝖺, 𝖻, 𝖼` have total `m + 3h + 1`. |
| L85 | `F3_total_pq` | fam3 | Proposition 6.3: `φ` and `q^j` (`j ∈ Q`) have total `m + 3h + 1`. |
| L86 | `F3_basic` | fam3 | Proposition 6.3 (l. 972–974): nonnegative integral generators, every coordinate vanishing in one of them. |
| L87 | `F3_core` | fam3 | Proposition 6.3: Lemma 3.1 applies. |
| L88 | `F3_Q_ub` | fam3 | Proposition 6.3 (l. 975–976): `max_g g_j = 1` for `j ∈ Q`. |
| L89 | `F3_H_lb` | fam3 | Proposition 6.3 (l. 975–978): `v(H ∪ {p₃}) = 3h+2`, `v(H ∪ {p₁}) = 3h+1`, `v(H) = 3h-1` (lower bounds), and `𝖺(H) = 3h - 1`. |
| L90 | `F3_stage1` | fam3 | Proposition 6.3, Leximin (l. 982–985), stage 1: `x ≥ 1_N` gives `x = 1` on `Q` and on `{p₁, p₂}`. |
| L91 | `F3_stage2` | fam3 | Proposition 6.3, Leximin (l. 985–987), stage 2: if `x = 1` on `{p₁, p₂} ∪ Q` and `x ≥ 2` on `{p₃} ∪ H`, then `x(H ∪ {p₁}) ≥ 3h+1` gives `x(H) ≥ 3h`, and `x(H) + x_{p₃} = 3h + 2` gives `x_{p₃} ≤ 2`. |
| L92 | `F3_stage3` | fam3 | Proposition 6.3, Leximin (l. 987–988), stage 3: `x = φ` below `H` and `x ≥ 3` on `H` force `x = 3` on `H` (`x(H) = 3h`). |
| L93 | `F3_lmin` | fam3 | **Proposition 6.3**: `Lmin(v) = 1_{{p₁,p₂}∪Q} + 2e_{p₃} + 3·1_H` (Lemma 3.3 with levels `1 < 2 < 3`, l. 980–988). |
| L94 | `F3_cut` | fam3 | Proposition 6.3 (l. 958–964, 978): `(P, H)` is a cut, `v(H) = 3h - 1 < 3h = φ(H)`. |
| L95 | `F3_links_Q` | fam3 | Proposition 6.3, Indecomposability (l. 990–991): a player `j ∈ Q` has `v({j, i}) ≥ 1` for every other `i`. |
| L96 | `F3_links_m3` | fam3 | Proposition 6.3, Indecomposability for `Q = ∅` (`m = 3`, l. 991–994; `r_h = h + 2`): `v({p₁, r_h}) = 2`, `v({p₃, r_h}) = 3`, `v({r_i, r_h}) ≥ 3`, and `v({p₁, p₃, r_h}) = 4 < 5 = v({p₁, p₂, p₃, r_h})`. |
| L97 | `F3_indec` | fam3 | **Proposition 6.3**: `v` is indecomposable (l. 990–994). |
| L98 | `FA_total` | famA | Proposition 7.5 (l. 1173–1177): all rows have total `p + q + 4`. |
| L99 | `FA_basic` | famA | Proposition 7.5 (l. 1173–1177): nonnegative integral rows; zeros: `x_i` in `A₃^i`, `y₁` and `f` in `A₁`, `y_j` (`j ≥ 2`) in `A₄^j`, `g` in `A₂`. |
| L100 | `FA_core` | famA | Proposition 7.5: Lemma 3.1 applies. |
| L101 | `FA_rows` | famA | Proposition 7.5 (l. 1178–1187): every row has `A(P) + A_f = p + 2` and `A(Q) + A_g = q + 2`, `A_{y₁} + A_{x_i} ≤ 2`, and `A_f ≤ A_g` (equality in `A₀`); `A₂` vanishes on `{f, g}`. |
| L102 | `FA_floor` | famA | Proposition 7.5, Leximin (l. 1189–1193): every `x ∈ Core(v)` with `x ≥ 1_N` equals `φ`. |
| L103 | `FA_lmin` | famA | **Proposition 7.5**: `Lmin(v) = 1_{P∪Q} + 2·1_{f,g}`. |
| L104 | `FA_split` | famA | Proposition 7.5 (l. 1155–1159, 1194): `(P ∪ Q, {f, g})` is a cut, `v({f, g}) = 0` (at `A₂`) `< 4 = φ(f) + φ(g)`, and `P ∪ {f}`, `Q ∪ {g}` are tight at `φ`. |
| L105 | `FB_total` | famB | Proposition 7.6 (l. 1214–1215): the four rows have total `3q - 1`. |
| L106 | `FB_basic` | famB | Proposition 7.6 (l. 1214–1216): nonnegative integral rows; every coordinate vanishes in one of them. |
| L107 | `FB_core` | famB | Proposition 7.6: Lemma 3.1 applies. |
| L108 | `FB_rows` | famB | Proposition 7.6 (l. 1216–1225): `B_a + B_f = q`, `B(Q) + B_g = 2q - 1`, `max B(Q ∖ {y₁}) = q - 1`, `max (B_a + B(Q ∖ {y₂})) = q`, and `B_f + B_g ≥ q` with equality at `B₁`. |
| L109 | `FB_floor` | famB | Proposition 7.6, Leximin (l. 1226–1230): every `x ∈ Core(v)` with `x ≥ 1_N` equals `φ`. |
| L110 | `FB_lmin` | famB | **Proposition 7.6**: `Lmin(v) = 1_{{a}∪Q} + (q-1)·1_{f,g}` (levels `1 < q - 1`). |
| L111 | `FB_split` | famB | Proposition 7.6 (l. 1201–1205, 1231–1232): `({a} ∪ Q, {f, g})` is a cut, `v({f, g}) = q < 2q - 2 = φ(f) + φ(g)`, and `{a, f}`, `Q ∪ {g}` are tight at `φ`. |

## Not formalized (and why)

* **Lemma 4.2 (strict cover)**, and hence **Theorem 4.3, Proposition 4.5, Corollary 4.6,
  Lemma 5.4**, and **Proposition 5.5 for `|H| = 3`**, which is the single missing pair
  `(m, h) = (2, 3)` of Theorem 2.4's "only if".
  * Lemma 4.2 needs a finite theorem of the alternative with a *strictly* positive solution.
    That is Farkas or Motzkin for finitely many vectors, or closedness of a finitely generated
    cone.
  * **Mathlib check:** `Mathlib/Analysis/Convex/Cone/Dual.lean` has only the geometric Farkas
    lemma, `ProperCone.hyperplane_separation(_point)`, for *closed* cones. Nothing in Mathlib
    shows that a finitely generated cone is closed, and Minkowski–Weyl is not proved:
    `Geometry/Convex/Cone/DualFinite.lean` only defines `DualFG`. There is no LP duality.
  * Lemma 4.2 would reduce to one Farkas call plus `no_improve`. The system is: `λ ≥ 0` on the
    proper tight coalitions, slack variables `σ ≥ 0`, and a free `κ`, with
    `Σλ_T 1_T = κ` on `H` and `Σλ_T 1_T + σ - κ = -1` on `L`. Its alternative is exactly
    `d ∈ 𝒟`, `d ≥ 0` on `L`, `d(L) > 0`.
  * Theorem 4.3 additionally needs the vertex decomposition of the exact-cover polytope `𝒫_H`:
    a polytope is the convex hull of finitely many vertices, and vertex supports are linearly
    independent. Proving finite Farkas and the polytope decomposition from scratch was not attempted.
  * No explicit parametric dual certificate exists here: the statements quantify over all
    games.
* **Existence of `Lmin(v)`.** Corollary 2.6 is stated for any `ψ` with `IsLmin v ψ`. "Every such
  game is an exact partition game" holds whenever the leximin allocation exists, which needs
  compactness and is not formalized.
* **Theorem 2.2** is not proved; it is the hypothesis `LlerenaMauriLorenz` (Lorenz half only).
  Its Dutta–Ray half is neither stated nor used.
* Lemma A.2(ii) and the introduction's vertex-enumeration computations (not attempted).

## Faithfulness notes (read these)

1. **Theorem 2.2 as a hypothesis.**
   * `LlerenaMauriLorenz` quantifies over all `n`, all `v` with `v(∅) = 0` (the paper's games),
     and all `x ∈ Core(v)` with the exact partition property, and concludes
     `LorenzDominates x y` for every other core allocation `y`. "Balanced" is implied by
     `x ∈ Core v`.
   * `topSum x k` is the sum of the first `k` entries of `(θ x).reverse`, i.e. of the `k`
     largest coordinates. `k` ranges over all of `ℕ`; for `k ≥ n` both sides are the total, so
     this is equivalent to the paper's `k = 1..n`.
   * Lemma 2.3 and Cor. 2.6 (five players) carry `hLM` and `v ∅ = 0`. If
     `LlerenaMauriLorenz` were misformalized and false, those two results would be vacuous. It
     is the literal Lorenz statement of the cited theorem.
2. **Families.**
   * The general games are checked to equal the kernel-certified corner instances
     (`Sanity.lean`: `F1.game 4 = fam1m4`, `F2.game 2 4 = fam2m2h4`, `F3.game 3 2 = ex27`,
     `F3.game 3 3 = fam3m3h3`, `FA.game 2 2 = famA22`, `FB.game 3 = famB3`, and equal `ψ`'s).
   * In Prop. 7.5 the paper leaves open which "other coordinate" of `A₃^i` receives `2`.
     `FA.oth` picks `x₂` for `i = 1` and `x₁` otherwise. This matches the existing `(2,2)`
     instance, and the proof works for any choice.
   * Prop. 6.3's remark "its poorer side has two payoff levels" is not stated separately; it
     can be read off `F3.psi`.
   * Each `Lmin` claim is stated as `IsLmin (Fx.game …) (Fx.psi …)`. `Fx.psi` is the paper's
     formula for `φ`.
3. **Theorem 2.4 / 2.5 packaging.**
   * `SlackCutRealized m h` and `TightSplitRealized p q` (existing definitions) include
     integrality, and for 2.4 indecomposability. For the "if" direction this is the paper's
     "can be chosen integer-valued and indecomposable".
   * As hypotheses of the "only if" direction these extras make `theorem_2_4_only_if` and
     `theorem_2_5_only_if` formally weaker than the paper. The general lemmas they use
     (`cor_4_4`, `prop_5_2`, `prop_5_5_h2`, `prop_7_4`) are stated for arbitrary
     zero-normalized exact games. Neither definition requires `v(∅) = 0`, and no necessity
     proof needs it: `crossing_budget_ne` replaces `crossing_budget`'s `v ∅ = 0` by a
     nonempty intersection.
4. **Strengthenings** (hypotheses dropped because the proof does not use them):
   * Cor. 4.4: no zero-normalization.
   * Lemma 5.1: `φ ∈ Core(v)` instead of `φ = Lmin(v)`. The cut `(L, {r})` is replaced by
     `r ∉ L`, `insert r L = univ`.
   * Lemma 5.3: "proper" and `H ≠ N` dropped.
   * Prop. 5.5 (`|H| = 2`): no zero-normalization.
5. **Changed proofs** (statements as in the paper):
   * The protector coalitions of Prop. 5.2 come from `lmin_transfer`, the egalitarian core
     property proved directly by an `ε`-transfer and the leximin order (as the paper remarks on
     l. 717, Arin–Iñarra), not from Lemma 4.2.
   * Prop. 5.5 for `|H| = 2` uses a new elementary argument (`m2h2_bound`, `prop_m2_h2`), not
     the paper's packets.
6. **Lemma 7.3.**
   * `d ∈ 𝒟_L` is `InDL … d` for `d : Fin n → ℝ`; only `d` on `L` matters.
   * (ii) is the inequality (`eq:istar`) in `ℕ`.
   * (i) is proved by extending `d` (`extL`) and applying Lemma 4.1, as in the paper.
7. **Lemma 4.1** is in the paper's tangent-cone form (`InTangent`). `tangent_core` proves the
   paper's remark that `φ + td ∈ core(v)` for small `t`.
8. **Truth checks.** Every finite inequality claimed in the family lemmas was brute-forced
   in exact arithmetic for `m ≤ 11`, `h ≤ 8`, `p, q ≤ 6`, `q ≤ 9` before the proofs were written.
   The script is `gen/check_families.py` (`python3 gen/check_families.py` prints `ALL OK`);
   it re-implements the generators. All of these lemmas are now proved in Lean.
