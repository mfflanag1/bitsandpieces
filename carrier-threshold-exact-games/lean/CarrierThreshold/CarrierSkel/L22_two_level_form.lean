import CarrierThreshold.CarrierSkel.DefsCommon

/-!
# Lemma L22: `two_level_form`

Group: game. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- A nonnegative vector with at most two levels on `S` is `α 1_S + δ 1_A` with `α, δ ≥ 0` (note.md
Lemma 3, l. 84).

**Proof hint.** Take `i₀ ∈ S` minimising and `i₁ ∈ S` maximising `wt` (`Finset.exists_min_image`,
`Finset.exists_max_image`). Put `α = wt i₀`, `δ = wt i₁ - wt i₀`, `A = S.filter (fun i => wt i =
wt i₁)` (contains `i₁`). Every `i ∈ S` has `wt i = wt i₀` or `wt i = wt i₁`: otherwise `i₀, i,
i₁` witness `ThreeLevels` (strict inequalities `wt i₀ < wt i < wt i₁`). Then check both cases
(`ind`, `Finset.mem_filter`; if `wt i₀ = wt i₁` then `δ = 0`). -/
theorem two_level_form {n : ℕ} {S : Finset (Fin n)} {wt : Fin n → ℝ} (hwt : ∀ i, 0 ≤ wt i)
    (hSne : S.Nonempty) (h : ¬ ThreeLevels S wt) :
    ∃ α δ : ℝ, 0 ≤ α ∧ 0 ≤ δ ∧ ∃ A ⊆ S, A.Nonempty ∧ ∀ i ∈ S, wt i = α + δ * ind A i := by
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image S wt hSne
  obtain ⟨i₁, hi₁, hmax⟩ := Finset.exists_max_image S wt hSne
  refine ⟨wt i₀, wt i₁ - wt i₀, hwt i₀, sub_nonneg.mpr (hmin i₁ hi₁),
    S.filter (fun i => wt i = wt i₁), Finset.filter_subset _ _,
    ⟨i₁, Finset.mem_filter.mpr ⟨hi₁, rfl⟩⟩, ?_⟩
  intro i hi
  by_cases hw1 : wt i = wt i₁
  · have hiA : i ∈ S.filter (fun i => wt i = wt i₁) := Finset.mem_filter.mpr ⟨hi, hw1⟩
    rw [ind, if_pos hiA, hw1]
    ring
  · have hi0 : wt i = wt i₀ := by
      by_contra hne
      apply h
      refine ⟨i₀, hi₀, i, hi, i₁, hi₁, fun e => hne e.symm, hw1, ?_⟩
      intro e
      apply hw1
      linarith [hmin i hi, hmax i hi]
    have hiA : i ∉ S.filter (fun i => wt i = wt i₁) := fun hm => hw1 (Finset.mem_filter.mp hm).2
    rw [ind, if_neg hiA, hi0]
    ring

end CarrierSkel
