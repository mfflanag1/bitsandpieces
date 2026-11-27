import CoalitionSize.Coalition.L01_coll_perm
import CoalitionSize.Coalition.L02_coll_inv
import CoalitionSize.Coalition.L03_coll_one_mul
import CoalitionSize.Coalition.L04_load_sum
import CoalitionSize.Coalition.L05_F_bdd
import CoalitionSize.Coalition.L06_le_F
import CoalitionSize.Coalition.L07_F_le_cover
import CoalitionSize.Coalition.L08_F_nonneg
import CoalitionSize.Coalition.L09_F_perm_le
import CoalitionSize.Coalition.L10_F_perm
import CoalitionSize.Coalition.L11_symGroup_card_pos
import CoalitionSize.Coalition.L12_avg_bounds
import CoalitionSize.Coalition.L13_ract_facts
import CoalitionSize.Coalition.L14_agg_ract
import CoalitionSize.Coalition.L15_sum_symAvg
import CoalitionSize.Coalition.L16_symAvg_radmissible
import CoalitionSize.Coalition.L17_symAvg_dp
import CoalitionSize.Coalition.L18_ract_mul
import CoalitionSize.Coalition.L19_symAvg_equiv
import CoalitionSize.Coalition.L20_embed_facts
import CoalitionSize.Coalition.L21_kappa_ge_one
import CoalitionSize.Coalition.L22_bool_cover
import CoalitionSize.Coalition.L23_bool_budget
import CoalitionSize.Coalition.L24_bool_dp
import CoalitionSize.Coalition.L25_boolDP_one
import CoalitionSize.Coalition.L26_bool_admissible
import CoalitionSize.Coalition.L27_dp_mono
import CoalitionSize.Coalition.L28_wp_dp
import CoalitionSize.Coalition.L29_lad_prod
import CoalitionSize.Coalition.L30_ladder_scalar
import CoalitionSize.Coalition.L31_prod_head
import CoalitionSize.Coalition.L32_ladderVal_diag
import CoalitionSize.Coalition.L33_ladder_up
import CoalitionSize.Coalition.L34_ladder_down
import CoalitionSize.Coalition.L35_Q_closed
import CoalitionSize.Coalition.L36_Q_sq_lower
import CoalitionSize.Coalition.L37_sqrt_le_B
import CoalitionSize.Coalition.L38_Q_sq_wallis
import CoalitionSize.Coalition.L39_Q_asymp
import CoalitionSize.Coalition.L40_rho_asymp
import CoalitionSize.Coalition.L41_B_decomp
import CoalitionSize.Coalition.L42_B_asymp
import CoalitionSize.Coalition.CertS2
import CoalitionSize.Coalition.Sanity

/-!
# Coalition skeleton: main theorems, assembled from the lemma files

No `sorry` here: every theorem is proved from the lemmas `L01`–`L42` (all proved), the
existing `FanoK3.lean`, and the generated certificate `CertS2.lean` (fully proved). See `CoalitionSize/Coalition/STATEMENTS.md` for the map to note.tex.

* (a) `prop:fano`: `κ ≥ 11/10` for EVERY nonnegative covering single-owner DP (or WP) rule on the
  Fano institution `I_7`; `FanoK3`'s symmetrisation assumption is discharged (P9 Lemma 5.2).
* (b) `prop:fano`: `κ ≥ 13/9` for every such rule that is `s`-DP (or `s`-WP), `s ≥ 2`.
* (c) `thm:arity3`, scalar part: the ladder certificate gives `B_s`; `B_s` is the optimum over
  ladder lengths; exact values; `Q_M` closed form and lower bound; `B_s ≥ √(s/6)`;
  `B_s/√s → √(2π)/(3√e)`.
-/

namespace Coalition.Main

open Finset Filter Topology Coalition

/-! ## (a), (b) The Fano institution -/

/-- P9 Lemma 5.2 (symmetrisation) on `I_7`: the average of a rule over `GL(3,2) × S₅` is again
nonnegative, covering, `s`-destruction-proof, has the same factor, and is invariant. -/
theorem symmetrisation {y : RProfile → Fin 5 → ℝ} {κ : ℝ} {s : ℕ} (h : RAdmissible y κ)
    (hdp : DP s y) :
    RAdmissible (symAvg y) κ ∧ DP s (symAvg y) ∧
      ∀ g σ, FanoK3.IsColl g → ∀ b i, symAvg y (ract g σ b) (σ.symm i) = symAvg y b i :=
  ⟨symAvg_radmissible h, symAvg_dp hdp, fun _ σ hg b i => symAvg_equiv y hg σ b i⟩

/-- `FanoK3`'s hypothesis `Admissible` holds for the restriction to 0/1 profiles of the group
average of any nonnegative covering single-owner DP rule with factor `κ`. -/
theorem fanoK3_admissible {y : RProfile → Fin 5 → ℝ} {κ : ℝ} (h : RAdmissible y κ)
    (hdp : DP 1 y) : FanoK3.Admissible (fun P i => symAvg y (embed P) i) κ :=
  bool_admissible (symAvg_radmissible h) (symAvg_dp hdp)
    (fun _ σ hg b i => symAvg_equiv y hg σ b i)

/-- `prop:fano`: every nonnegative covering rule on `I_7` that is destruction-proof for single
owners has factor at least `11/10`. -/
theorem kappa_ge_eleven_tenths (y : RProfile → Fin 5 → ℝ) (κ : ℝ) (h : RAdmissible y κ)
    (hdp : DP 1 y) : 11 / 10 ≤ κ :=
  FanoK3.kappa_ge _ κ (fanoK3_admissible h hdp)

/-- `prop:fano`: the same for withholding-proofness for single owners (WP implies DP). -/
theorem kappa_ge_eleven_tenths_wp (y : RProfile → Fin 5 → ℝ) (κ : ℝ) (h : RAdmissible y κ)
    (hwp : WP 1 y) : 11 / 10 ≤ κ :=
  kappa_ge_eleven_tenths y κ h (wp_dp hwp)

/-- `prop:fano`: `κ_s^DP(I_7) ≥ 13/9` for every `s ≥ 2` (class-2 certificate at `s = 2`;
larger `s` is a stronger hypothesis). -/
theorem kappa_ge_thirteen_ninths {s : ℕ} (hs : 2 ≤ s) (y : RProfile → Fin 5 → ℝ) (κ : ℝ)
    (h : RAdmissible y κ) (hdp : DP s y) : 13 / 9 ≤ κ := by
  have h2 : DP 2 y := dp_mono hs hdp
  exact CertS2.kappa_ge _ κ (fanoK3_admissible h (dp_mono (by norm_num) h2))
    (bool_dp (symAvg_dp h2))

/-- `prop:fano`: the same for `s`-withholding-proofness, `s ≥ 2`. -/
theorem kappa_ge_thirteen_ninths_wp {s : ℕ} (hs : 2 ≤ s) (y : RProfile → Fin 5 → ℝ) (κ : ℝ)
    (h : RAdmissible y κ) (hwp : WP s y) : 13 / 9 ≤ κ :=
  kappa_ge_thirteen_ninths hs y κ h (wp_dp hwp)

/-- `prop:fano`: both bounds beat the ladder (`B_1 = 1`, `B_2 = 4/3`). -/
theorem fano_beats_ladder : (B 1 : ℚ) < 11 / 10 ∧ B 2 < 13 / 9 :=
  ⟨Sanity.fano_vs_ladder.1, Sanity.fano_vs_ladder.2.1⟩

/-! ## (c) The scalar ladder of `thm:arity3` -/

/-- Ladder certificate of length `M` (any `M ≥ 1`): seed `3q_1 ≥ 1`, rungs
`(a_m+1) q_m ≥ a_m q_{m-1}` with `a_m = min(s-1, 2m-2)`, terminal coverage `z + 2q_M ≥ 1` and
budget `z + 2M q_M ≤ κ` give `κ ≥ 1 + 2(M-1)/3 · P_{M,s}`, which is at most `B_s`. -/
theorem ladder_bound (s M : ℕ) (hs : 1 ≤ s) (hM : 1 ≤ M) (q : ℕ → ℝ) (z κ : ℝ)
    (seed : 1 ≤ 3 * q 1)
    (step : ∀ m, 2 ≤ m → m ≤ M → (lad s m : ℝ) * q (m - 1) ≤ ((lad s m : ℝ) + 1) * q m)
    (term : 1 ≤ z + 2 * q M) (bud : z + 2 * (M : ℝ) * q M ≤ κ) :
    (ladderVal M s : ℝ) ≤ κ ∧ ladderVal M s ≤ B s := by
  refine ⟨ladder_scalar s M hM q z κ seed step term bud, ?_⟩
  rw [← ladderVal_diag s hs]
  rcases le_total M s with hMs | hsM
  · exact ladder_up s M hM hMs
  · exact ladder_down s M hs hsM

/-- At the optimal length `M = s` the ladder certificate gives `κ ≥ B_s` (note.tex l. 206). -/
theorem ladder_bound_B (s : ℕ) (hs : 1 ≤ s) (q : ℕ → ℝ) (z κ : ℝ) (seed : 1 ≤ 3 * q 1)
    (step : ∀ m, 2 ≤ m → m ≤ s → (lad s m : ℝ) * q (m - 1) ≤ ((lad s m : ℝ) + 1) * q m)
    (term : 1 ≤ z + 2 * q s) (bud : z + 2 * (s : ℝ) * q s ≤ κ) : (B s : ℝ) ≤ κ := by
  have := ladder_scalar s s hs q z κ seed step term bud
  rwa [ladderVal_diag s hs] at this

/-- `B_s` is the optimum of the ladder over its length (the brute force of `ladder_table.py`). -/
theorem B_is_ladder_max (s : ℕ) (hs : 1 ≤ s) :
    (∀ M, 1 ≤ M → ladderVal M s ≤ B s) ∧ ladderVal s s = B s := by
  refine ⟨fun M hM => ?_, ladderVal_diag s hs⟩
  rw [← ladderVal_diag s hs]
  rcases le_total M s with hMs | hsM
  · exact ladder_up s M hM hMs
  · exact ladder_down s M hs hsM

/-- The exact values in `thm:arity3` (note.tex l. 208–209). -/
theorem B_values :
    B 1 = 1 ∧ B 2 = 4 / 3 ∧ B 3 = 43 / 27 ∧ B 4 = 7 / 4 ∧ B 5 = 2149 / 1125 ∧
      B 6 = 493 / 243 ∧ B 12 = 2873809 / 1102248 := by
  decide +kernel

/-- `Q_M = 4^M / (2 binom(2M,M)) ≥ ½ √(3M+1)` (note.tex l. 204). -/
theorem Q_facts (M : ℕ) (hM : 1 ≤ M) :
    Q M = 4 ^ M / (2 * (M.centralBinom : ℚ)) ∧ Real.sqrt (3 * M + 1) / 2 ≤ (Q M : ℝ) := by
  refine ⟨Q_closed M hM, ?_⟩
  obtain ⟨hsq, hnn⟩ := Q_sq_lower M hM
  have hsq' : (3 * (M : ℝ) + 1) / 4 ≤ (Q M : ℝ) ^ 2 := by
    have := (Rat.cast_le (K := ℝ)).mpr hsq
    push_cast at this
    exact this
  have hnn' : (0 : ℝ) ≤ Q M := by exact_mod_cast hnn
  have h4 : Real.sqrt (3 * M + 1) / 2 = Real.sqrt ((3 * M + 1) / 4) := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4, ← Real.sqrt_sq hnn']
  exact Real.sqrt_le_sqrt hsq'

/-- `B_s ≥ √(s/6)` (the scalar half of `K_3^DP(s) ≥ √(s/6)`, note.tex l. 198). -/
theorem B_ge_sqrt (s : ℕ) (hs : 1 ≤ s) : Real.sqrt ((s : ℝ) / 6) ≤ (B s : ℝ) :=
  sqrt_le_B s hs

/-- `B_s / √s → √(2π)/(3√e) ≈ 0.507` (note.tex l. 207–208). -/
theorem B_asymptotic :
    Tendsto (fun s : ℕ => (B s : ℝ) / Real.sqrt s) atTop
      (𝓝 (Real.sqrt (2 * Real.pi) / (3 * Real.sqrt (Real.exp 1)))) :=
  B_asymp

end Coalition.Main
