import CarrierThreshold.CarrierSkel.L01_exists_shrink
import CarrierThreshold.CarrierSkel.L02_cone_caratheodory
import CarrierThreshold.CarrierSkel.L03_cone_indep_closed
import CarrierThreshold.CarrierSkel.L04_cone_closed
import CarrierThreshold.CarrierSkel.L05_farkas_cone
import CarrierThreshold.CarrierSkel.L06_farkas_ineq
import CarrierThreshold.CarrierSkel.L07_etaFeasible_iff
import CarrierThreshold.CarrierSkel.L08_cert_of_rows
import CarrierThreshold.CarrierSkel.L09_eta_farkas
import CarrierThreshold.CarrierSkel.L10_cert_pos
import CarrierThreshold.CarrierSkel.L11_exists_min_cert
import CarrierThreshold.CarrierSkel.L12_cert_dir
import CarrierThreshold.CarrierSkel.L13_cert_step
import CarrierThreshold.CarrierSkel.L14_min_cert_indep
import CarrierThreshold.CarrierSkel.L15_slack_facts
import CarrierThreshold.CarrierSkel.L16_exists_min_diff
import CarrierThreshold.CarrierSkel.L17_ci_of_nonpos
import CarrierThreshold.CarrierSkel.L18_not_ci_infeasible
import CarrierThreshold.CarrierSkel.L19_tight_point_bounds
import CarrierThreshold.CarrierSkel.L20_two_level_witness
import CarrierThreshold.CarrierSkel.L21_cert_pairing
import CarrierThreshold.CarrierSkel.L22_two_level_form
import CarrierThreshold.CarrierSkel.L23_three_levels
import CarrierThreshold.CarrierSkel.L24_superadd
import CarrierThreshold.CarrierSkel.L25_codim_one_mem_core
import CarrierThreshold.CarrierSkel.L26_ci_codim_one
import CarrierThreshold.CarrierSkel.L27_ci_pair
import CarrierThreshold.CarrierSkel.L28_ci_le
import CarrierThreshold.CarrierSkel.L29_card_le_three
import CarrierThreshold.CarrierSkel.L30_sel_eq_triple
import CarrierThreshold.CarrierSkel.L31_sound_dep
import CarrierThreshold.CarrierSkel.L32_sound_incons
import CarrierThreshold.CarrierSkel.L33_sound_sol
import CarrierThreshold.CarrierSkel.L34_ssum_cast
import CarrierThreshold.CarrierSkel.L35_reduced33
import CarrierThreshold.CarrierSkel.L36_reduced42
import CarrierThreshold.CarrierSkel.L37_zero_floor
import CarrierThreshold.CarrierSkel.L38_levels_data
import CarrierThreshold.CarrierSkel.L39_heights_of_cert
import CarrierThreshold.CarrierSkel.L40_push_identity
import CarrierThreshold.CarrierSkel.L41_kernel_transfer
import CarrierThreshold.CarrierSkel.L42_idx_injOn
import CarrierThreshold.CarrierSkel.L43_zeta_idx
import CarrierThreshold.CarrierSkel.L44_reduced_eq
import CarrierThreshold.CarrierSkel.L45_reduced_pos
import CarrierThreshold.CarrierSkel.L46_reduced_indep
import CarrierThreshold.CarrierSkel.L47_reduced_heights
import CarrierThreshold.CarrierSkel.L48_ker33
import CarrierThreshold.CarrierSkel.L49_sums33
import CarrierThreshold.CarrierSkel.L50_vec33_idx
import CarrierThreshold.CarrierSkel.L51_ker42
import CarrierThreshold.CarrierSkel.L52_sums42
import CarrierThreshold.CarrierSkel.L53_vec42_idx
import CarrierThreshold.CarrierSkel.L54_witness42
import CarrierThreshold.CarrierSkel.L55_case33
import CarrierThreshold.CarrierSkel.L56_case42_two
import CarrierThreshold.CarrierSkel.L57_case42_one
import CarrierThreshold.CarrierSkel.L58_classify
import CarrierThreshold.CarrierSkel.L59_cert_cost_lb
import CarrierThreshold.CarrierSkel.L60_ci_six_hard
import CarrierThreshold.CarrierSkel.L61_restr_facts
import CarrierThreshold.CarrierSkel.L62_sum_padAlloc
import CarrierThreshold.CarrierSkel.L63_core_padGame
import CarrierThreshold.CarrierSkel.L64_padAlloc_mem_core
import CarrierThreshold.CarrierSkel.L65_exact_padGame
import CarrierThreshold.CarrierSkel.L66_carrierDiffs_pad
import CarrierThreshold.CarrierSkel.L67_etaSet_pad
import CarrierThreshold.CarrierSkel.L68_padSet_facts
import CarrierThreshold.CarrierSkel.L69_ci_five
import CarrierThreshold.CarrierSkel.L70_ci_le_six
import CarrierThreshold.CarrierSkel.Sanity

/-!
# Main theorems: the six/seven carrier threshold for exact games (note.md Theorems 1, 2)

Assembled from the skeleton lemmas `L01`–`L70`; no `sorry` in this file.  See
`STATEMENTS.md` for the map to note.md and the list of weakenings/strengthenings.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- **Theorem 1** (note.md l. 31): for an exact game with at most six players, every core
point `ψ` and every proper target `S` with `|S| ≥ 2`, some core point weakly improving every
member of `S` raises `x(S) - ψ(S)` to at least `γ_S(ψ)` (existential form of (CI)). -/
theorem carrier_ineq_le_six {n : ℕ} (hn : n ≤ 6) (w : Finset (Fin n) → ℝ) (hw : Exact w)
    (ψ : Fin n → ℝ) (hψ : ψ ∈ Core w) (S : Finset (Fin n)) (hSu : S ≠ univ)
    (hS2 : 2 ≤ S.card) : CI w ψ S :=
  ci_le_six hn hw hψ hSu hS2

/-- **Theorem 1**, extremal form: `γ_S(ψ) ≤ η_S(ψ)`. -/
theorem carrier_ineq_le_six' {n : ℕ} (hn : n ≤ 6) (w : Finset (Fin n) → ℝ) (hw : Exact w)
    (ψ : Fin n → ℝ) (hψ : ψ ∈ Core w) (S : Finset (Fin n)) (hSu : S ≠ univ)
    (hS2 : 2 ≤ S.card) (γ η : ℝ) (hγ : IsLeast (carrierDiffs w ψ S) γ)
    (hη : IsGreatest (etaSet w ψ S) η) : γ ≤ η :=
  ci_le (ci_le_six hn hw hψ hSu hS2) hγ hη

/-- **Theorem 1**, second sentence, `|S| = 2`, any number of players. -/
theorem carrier_ineq_pair {n : ℕ} (w : Finset (Fin n) → ℝ) (hw : Exact w) (ψ : Fin n → ℝ)
    (hψ : ψ ∈ Core w) (S : Finset (Fin n)) (hSu : S ≠ univ) (hS : S.card = 2) : CI w ψ S :=
  ci_pair hw hψ hS hSu

/-- **Theorem 1**, second sentence, `|N \ S| = 1`, any number of players. -/
theorem carrier_ineq_codim_one {n : ℕ} (w : Finset (Fin n) → ℝ) (hw : Exact w)
    (ψ : Fin n → ℝ) (hψ : ψ ∈ Core w) (S : Finset (Fin n)) (hS2 : 2 ≤ S.card)
    (hP : Sᶜ.card = 1) : CI w ψ S :=
  ci_codim_one hw hψ hS2 hP

/-- **Theorem 2**, every `n ≥ 7` (note.md l. 33–41, 71): the null-player extension of the
seven-player game `v = min{0, a, b}` to `n` players is exact; for the padded target
`S = {1,2,3}`, `γ_S(0) = 1`, `η_S(0) = 0`, and at the padded point `a/4`,
`γ_S = 3/4`, `η_S = 0`. -/
theorem carrier_fails_ge_seven {n : ℕ} (hn : 7 ≤ n) :
    Exact (padGame hn Carrier.vR) ∧ (0 : Fin n → ℝ) ∈ Core (padGame hn Carrier.vR) ∧
      padSet hn Carrier.S ≠ univ ∧ (padSet hn Carrier.S).card = 3 ∧
      IsLeast (carrierDiffs (padGame hn Carrier.vR) 0 (padSet hn Carrier.S)) 1 ∧
      IsGreatest (etaSet (padGame hn Carrier.vR) 0 (padSet hn Carrier.S)) 0 ∧
      (padAlloc Carrier.φ : Fin n → ℝ) ∈ Core (padGame hn Carrier.vR) ∧
      IsLeast (carrierDiffs (padGame hn Carrier.vR) (padAlloc Carrier.φ)
        (padSet hn Carrier.S)) (3 / 4) ∧
      IsGreatest (etaSet (padGame hn Carrier.vR) (padAlloc Carrier.φ)
        (padSet hn Carrier.S)) 0 := by
  have hw0 : Carrier.vR ∅ = 0 := (slack_facts Carrier.exact Carrier.zero_mem_core).1
  have h0 : (padAlloc (0 : Fin 7 → ℝ) : Fin n → ℝ) = 0 := by
    funext j; simp [padAlloc]
  have hS : Carrier.S ≠ univ := by decide
  have hcard : Carrier.S.card = 3 := by decide
  have hc0 := (padAlloc_mem_core hn hw0 (0 : Fin 7 → ℝ)).2 Carrier.zero_mem_core
  have hd0 := carrierDiffs_pad hn Carrier.vR 0 Carrier.S
  have he0 := etaSet_pad hn hw0 0 Carrier.S
  rw [h0] at hc0 hd0 he0
  refine ⟨exact_padGame hn Carrier.exact, hc0, (padSet_facts hn _).2 hS,
    (padSet_facts hn _).1.trans hcard, ?_, ?_, (padAlloc_mem_core hn hw0 _).2 Carrier.φ_mem_core,
    ?_, ?_⟩
  · rw [hd0]; exact Carrier.gamma_zero
  · rw [he0]; exact Carrier.eta_zero
  · rw [carrierDiffs_pad]; exact Carrier.gamma_phi
  · rw [etaSet_pad hn hw0]; exact Carrier.eta_phi

/-- **Theorem 2**, existential form: (CI) fails in every dimension `n ≥ 7`. -/
theorem carrier_not_ci_ge_seven {n : ℕ} (hn : 7 ≤ n) :
    ∃ w : Finset (Fin n) → ℝ, Exact w ∧ ∃ ψ ∈ Core w, ∃ S : Finset (Fin n),
      S ≠ univ ∧ 2 ≤ S.card ∧ ¬ CI w ψ S := by
  obtain ⟨hw, hψ, hSu, hcard, hγ, hη, -⟩ := carrier_fails_ge_seven hn
  refine ⟨_, hw, 0, hψ, _, hSu, by omega, fun h => ?_⟩
  have := ci_le h hγ hη
  norm_num at this

/-- **The threshold** (note.md l. 41): (CI) holds for all exact games with at most six
players and fails for some exact game in every dimension `n ≥ 7`. -/
theorem carrier_threshold :
    (∀ n ≤ 6, ∀ w : Finset (Fin n) → ℝ, Exact w → ∀ ψ ∈ Core w, ∀ S : Finset (Fin n),
      S ≠ univ → 2 ≤ S.card → CI w ψ S) ∧
    (∀ n, 7 ≤ n → ∃ w : Finset (Fin n) → ℝ, Exact w ∧ ∃ ψ ∈ Core w, ∃ S : Finset (Fin n),
      S ≠ univ ∧ 2 ≤ S.card ∧ ¬ CI w ψ S) :=
  ⟨fun _ hn w hw ψ hψ S hSu hS2 => carrier_ineq_le_six hn w hw ψ hψ S hSu hS2,
    fun _ hn => carrier_not_ci_ge_seven hn⟩

end CarrierSkel
