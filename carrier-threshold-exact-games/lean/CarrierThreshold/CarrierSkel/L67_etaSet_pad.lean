import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsPad
import CarrierThreshold.CarrierSkel.L63_core_padGame
import CarrierThreshold.CarrierSkel.L64_padAlloc_mem_core

/-!
# Lemma L67: `etaSet_pad`

Group: pad. Difficulty guess: medium. Uses: `core_padGame` (L63_core_padGame), `padAlloc_mem_core` (L64_padAlloc_mem_core).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Null padding does not change the achievable gains (note.md l. 71: `η_S` unchanged).

**Proof hint.** For `y` in the padded core, `core_padGame` gives `x = fun i => y (Fin.castLE h i) ∈ Core w`;
sums over `padSet h S` are sums over `S` (`Finset.sum_map`, `Fin.castLEEmb_apply`), and
`padAlloc ψ (Fin.castLE h i) = ψ i`; the floor conditions `∀ j ∈ padSet h S` become `∀ i ∈ S`
(`Finset.mem_map`). Conversely `x ↦ padAlloc x` (`padAlloc_mem_core`). -/
theorem etaSet_pad {m n : ℕ} (h : m ≤ n) {w : Finset (Fin m) → ℝ} (hw0 : w ∅ = 0) (ψ : Fin m → ℝ)
    (S : Finset (Fin m)) :
    etaSet (padGame h w) (padAlloc ψ) (padSet h S) = etaSet w ψ S := by
  have hmap : ∀ (f : Fin n → ℝ) (U : Finset (Fin m)), ∑ j ∈ padSet h U, f j = ∑ i ∈ U, f (Fin.castLE h i) := by
    intro f U
    unfold padSet
    exact Finset.sum_map U (Fin.castLEEmb h) f
  have hpadz : ∀ (z : Fin m → ℝ) (i : Fin m), padAlloc z (Fin.castLE h i) = z i := by
    intro z i
    simp [padAlloc]
  ext t
  simp only [etaSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, hy, hS, rfl⟩
    obtain ⟨-, hx⟩ := (core_padGame h hw0 y).1 hy
    refine ⟨fun i => y (Fin.castLE h i), hx, fun i hi => ?_, ?_⟩
    · have hmemi : Fin.castLE h i ∈ padSet h S := by
        unfold padSet
        exact Finset.mem_map.2 ⟨i, hi, rfl⟩
      have := hS (Fin.castLE h i) hmemi
      rwa [hpadz ψ i] at this
    · rw [hmap, hmap]
      simp only [hpadz]
  · rintro ⟨x, hx, hS, rfl⟩
    refine ⟨padAlloc x, (padAlloc_mem_core h hw0 x).2 hx, fun i hi => ?_, ?_⟩
    · unfold padSet at hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
      show padAlloc ψ (Fin.castLE h j) ≤ padAlloc x (Fin.castLE h j)
      rw [hpadz ψ j, hpadz x j]
      exact hS j hj
    · rw [hmap, hmap]
      simp only [hpadz]

end CarrierSkel
