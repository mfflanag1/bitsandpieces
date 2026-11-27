import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.L09_eta_farkas
import CarrierThreshold.CarrierSkel.L15_slack_facts
import CarrierThreshold.CarrierSkel.L16_exists_min_diff
import CarrierThreshold.CarrierSkel.L17_ci_of_nonpos
import CarrierThreshold.CarrierSkel.L18_not_ci_infeasible
import CarrierThreshold.CarrierSkel.L23_three_levels

/-!
# Lemma L27: `ci_pair`

Group: game. Difficulty guess: medium. Uses: `eta_farkas` (L09_eta_farkas), `slack_facts` (L15_slack_facts), `exists_min_diff` (L16_exists_min_diff), `ci_of_nonpos` (L17_ci_of_nonpos), `not_ci_infeasible` (L18_not_ci_infeasible), `three_levels` (L23_three_levels).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Theorem 1, second sentence, `|S| = 2` (note.md l. 31, Lemma 4(a) l. 87): a two-element target
cannot carry three floor levels.

**Proof hint.** `exists_min_diff` (`hS ▸ le_rfl`) gives `C₀`, `γ`. If `γ ≤ 0`, `ci_of_nonpos`. Else `by_contra
h`; `not_ci_infeasible` and `eta_farkas` give a certificate; `three_levels` gives `i j k ∈ S`
with pairwise distinct `wt`, hence pairwise distinct; then `({i, j, k} : Finset _).card = 3`
(`Finset.card_insert_of_notMem`, …) and `{i, j, k} ⊆ S` contradict `S.card = 2`
(`Finset.card_le_card`). -/
theorem ci_pair {n : ℕ} {w : Finset (Fin n) → ℝ} (hw : Exact w) {ψ : Fin n → ℝ}
    (hψ : ψ ∈ Core w) {S : Finset (Fin n)} (hS : S.card = 2) (hSu : S ≠ univ) : CI w ψ S := by
  obtain ⟨C₀, hC₀S, hne, hCS, hmin⟩ := exists_min_diff w ψ (by omega : 2 ≤ S.card)
  by_cases hγ0 : slack w ψ (Sᶜ ∪ C₀) - slack w ψ C₀ ≤ 0
  · exact ci_of_nonpos hψ hC₀S hne hCS hγ0
  push_neg at hγ0
  by_contra hnot
  obtain ⟨μ, lam, wt, hc⟩ := eta_farkas S (slack w ψ) _ (not_ci_infeasible hψ hC₀S hne hCS hnot)
  have hthree := three_levels hw hψ (by omega : 2 ≤ S.card) hγ0
    (fun C hC hCne hCneS => hmin C hC hCne hCneS) hc
  obtain ⟨i, hi, j, hj, k, hk, h1, h2, h3⟩ := hthree
  have hij : i ≠ j := by
    rintro rfl
    exact h1 rfl
  have hjk : j ≠ k := by
    rintro rfl
    exact h2 rfl
  have hik : i ≠ k := by
    rintro rfl
    exact h3 rfl
  have hsub : ({i, j, k} : Finset (Fin n)) ⊆ S := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have hcard : ({i, j, k} : Finset (Fin n)).card = 3 :=
    Finset.card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩
  have hle := Finset.card_le_card hsub
  omega

end CarrierSkel
