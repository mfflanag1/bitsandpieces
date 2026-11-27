import CarrierThreshold.CarrierSkel.DefsCommon

/-!
# Lemma L18: `not_ci_infeasible`

Group: game. Difficulty guess: easy. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- If (CI) fails, the η-program with gain `γ = slack(Sᶜ ∪ C₀) - slack(C₀)` is infeasible
(translation `x = ψ + d`, note.md Lemma 1, l. 77).

**Proof hint.** Given `d`, put `x = ψ + d` (`fun i => ψ i + d i`). `x ∈ Core w`: `∑ x = ∑ ψ + ∑ d = w univ`
(`Finset.sum_add_distrib`, `hψ.1`); `w T = ∑_T ψ - slack T ≤ ∑_T ψ + ∑_T d`. Then `t = ∑_S x -
∑_S ψ = ∑_S d ∈ etaSet`, `g = slack(Sᶜ ∪ C₀) - slack C₀ ∈ carrierDiffs`, `g ≤ t`, contradicting
`h`. -/
theorem not_ci_infeasible {n : ℕ} {w : Finset (Fin n) → ℝ} {ψ : Fin n → ℝ} (hψ : ψ ∈ Core w)
    {S C₀ : Finset (Fin n)} (hC : C₀ ⊆ S) (hne : C₀.Nonempty) (hCS : C₀ ≠ S)
    (h : ¬ CI w ψ S) :
    ¬ ∃ d, EtaFeasible (slack w ψ) S (slack w ψ (Sᶜ ∪ C₀) - slack w ψ C₀) d := by
  rintro ⟨d, hd⟩
  obtain ⟨hd0, hdT, hdS, hdγ⟩ := hd
  have hψ' : ∑ i, ψ i = w univ ∧ ∀ T : Finset (Fin n), w T ≤ ∑ i ∈ T, ψ i := hψ
  have hcore : (fun i => ψ i + d i) ∈ Core w := by
    refine ⟨?_, fun T => ?_⟩
    · dsimp only
      rw [Finset.sum_add_distrib, hd0, add_zero]
      exact hψ'.1
    · dsimp only
      rw [Finset.sum_add_distrib]
      have h1 := hdT T
      simp only [slack] at h1
      linarith
  apply h
  refine ⟨∑ i ∈ S, d i, ⟨fun i => ψ i + d i, hcore, fun i hi => ?_, ?_⟩, _, ⟨C₀, hC, hne, hCS, rfl⟩, hdγ⟩
  · exact le_add_of_nonneg_right (hdS i hi)
  · simp only [Finset.sum_add_distrib]
    ring

end CarrierSkel
