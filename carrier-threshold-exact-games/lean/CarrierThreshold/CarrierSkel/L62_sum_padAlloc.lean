import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsPad

/-!
# Lemma L62: `sum_padAlloc`

Group: pad. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Sums of a zero-extended allocation only see old players.

**Proof hint.** `∑ i ∈ restr h T, x i = ∑ j ∈ (restr h T).map (Fin.castLEEmb h), padAlloc x j`
(`Finset.sum_map`; `padAlloc x (Fin.castLE h i) = x i`: `padAlloc`, `dif_pos i.isLt`). The image
`(restr h T).map _` is `T.filter (fun j => j.val < m)`; terms of `T` with `m ≤ j.val` are `0`
(`dif_neg`), so `Finset.sum_filter_of_ne`/`Finset.sum_subset` closes it. -/
theorem sum_padAlloc {m n : ℕ} (h : m ≤ n) (x : Fin m → ℝ) (T : Finset (Fin n)) :
    ∑ j ∈ T, (padAlloc x : Fin n → ℝ) j = ∑ i ∈ restr h T, x i := by
  have h1 : ∑ i ∈ restr h T, x i = ∑ i ∈ restr h T, padAlloc x (Fin.castLEEmb h i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [padAlloc]
  have hsub : (restr h T).map (Fin.castLEEmb h) ⊆ T := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_map.1 hj
    simpa [restr] using hi
  have hzero : ∀ j ∈ T, j ∉ (restr h T).map (Fin.castLEEmb h) → padAlloc x j = 0 := by
    intro j hj hnot
    by_cases hlt : j.val < m
    · exfalso
      apply hnot
      have e : Fin.castLE h ⟨j.val, hlt⟩ = j := Fin.ext rfl
      refine mem_map.2 ⟨⟨j.val, hlt⟩, ?_, Fin.ext rfl⟩
      simp only [restr, mem_filter, mem_univ, true_and]
      rw [e]
      exact hj
    · simp [padAlloc, hlt]
  rw [h1, ← sum_map (restr h T) (Fin.castLEEmb h) (padAlloc x)]
  exact (sum_subset hsub hzero).symm

end CarrierSkel
