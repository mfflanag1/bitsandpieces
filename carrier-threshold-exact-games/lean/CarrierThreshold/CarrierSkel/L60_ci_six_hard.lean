import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsCases
import CarrierThreshold.CarrierSkel.L09_eta_farkas
import CarrierThreshold.CarrierSkel.L11_exists_min_cert
import CarrierThreshold.CarrierSkel.L14_min_cert_indep
import CarrierThreshold.CarrierSkel.L10_cert_pos
import CarrierThreshold.CarrierSkel.L15_slack_facts
import CarrierThreshold.CarrierSkel.L16_exists_min_diff
import CarrierThreshold.CarrierSkel.L17_ci_of_nonpos
import CarrierThreshold.CarrierSkel.L18_not_ci_infeasible
import CarrierThreshold.CarrierSkel.L23_three_levels
import CarrierThreshold.CarrierSkel.L58_classify
import CarrierThreshold.CarrierSkel.L59_cert_cost_lb

/-!
# Lemma L60: `ci_six_hard`

Group: cases. Difficulty guess: medium. Uses: `eta_farkas` (L09_eta_farkas), `exists_min_cert` (L11_exists_min_cert), `min_cert_indep` (L14_min_cert_indep), `cert_pos` (L10_cert_pos), `slack_facts` (L15_slack_facts), `exists_min_diff` (L16_exists_min_diff), `ci_of_nonpos` (L17_ci_of_nonpos), `not_ci_infeasible` (L18_not_ci_infeasible), `three_levels` (L23_three_levels), `classify` (L58_classify), `cert_cost_lb` (L59_cert_cost_lb).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Theorem 1 for six players in the splits `(3,3)` and `(4,2)` (note.md Assembly, l. 108).

**Proof hint.** `exists_min_diff` gives `C₀` and `γ` (`2 ≤ S.card`). If `γ ≤ 0`, `ci_of_nonpos`. Else `by_contra
h`; `not_ci_infeasible`, `eta_farkas`, `exists_min_cert` give a minimal certificate;
`min_cert_indep` (`slack_facts` for `s ≥ 0`; `S ≠ univ` since `univ.card = 6`) makes it
independent; `three_levels` gives `ThreeLevels`; `classify` gives `C` with `μ ≤ lam (Sᶜ ∪ C)`.
Since `γ ≤ slack(Sᶜ ∪ C) - slack C ≤ slack(Sᶜ ∪ C)`, `cert_cost_lb` (`μ ≥ 0` from `cert_pos`)
contradicts the certificate's `∑ lam s < γ μ`. -/
theorem ci_six_hard {w : Finset (Fin 6) → ℝ} (hw : Exact w) {ψ : Fin 6 → ℝ} (hψ : ψ ∈ Core w)
    {S : Finset (Fin 6)} (hS : S.card = 3 ∨ S.card = 4) : CI w ψ S := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by rcases hS with h | h <;> rw [h] <;> norm_num)
  obtain ⟨C₀, hC₀S, hC₀ne, hC₀S', hmin0⟩ :=
    exists_min_diff w ψ (S := S) (by rcases hS with h | h <;> omega)
  by_cases hγ : slack w ψ (Sᶜ ∪ C₀) - slack w ψ C₀ ≤ 0
  · exact ci_of_nonpos hψ hC₀S hC₀ne hC₀S' hγ
  · push_neg at hγ
    by_contra hCI
    have hfeas := not_ci_infeasible hψ hC₀S hC₀ne hC₀S' hCI
    obtain ⟨μ0, lam0, wt0, hc0⟩ := eta_farkas S (slack w ψ) _ hfeas
    obtain ⟨μ, lam, wt, hc, hmin⟩ := exists_min_cert ⟨μ0, lam0, wt0, hc0⟩
    have hsl := (slack_facts hw hψ).2.1
    have hSu : S ≠ Finset.univ := by
      intro h
      rw [h] at hS
      rcases hS with h' | h' <;> simp at h'
    have hI := min_cert_indep hc hmin hsl hγ hSne hSu
    have hμpos := (cert_pos hc hsl hγ hSne).1
    have h3 : ThreeLevels S wt :=
      three_levels hw hψ (by rcases hS with h | h <;> omega) hγ
        (fun C hCS hCne hCS' => hmin0 C hCS hCne hCS') hc
    obtain ⟨C, hCS, hCne, hCS', hμC⟩ := classify hS hsl hγ hc hI h3
    obtain ⟨hlam, _, _, _, hcost⟩ := id hc
    have hD := hmin0 C hCS hCne hCS'
    have hle : slack w ψ (Sᶜ ∪ C₀) - slack w ψ C₀ ≤ slack w ψ (Sᶜ ∪ C) := by
      linarith [hsl C]
    have hlb := cert_cost_lb hsl hlam hμpos.le (Sᶜ ∪ C) hμC hle hγ.le
    linarith

end CarrierSkel
