import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsCases

/-!
# Lemma L54: `witness42`

Group: maps. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- A residual column with quotient image `(±1, 1, 1)` is a carrier coalition `Sᶜ ∪ C` with `C`
nonempty and proper (the column `1_456` of the exceptional collection, note.md l. 99–100).

**Proof hint.** From `vec42_idx`-style computation (or splitting on memberships, `simp [vec42, idx42]` at the
hypotheses): `p₁ ∈ T`, `p₂ ∈ T`, and exactly one of `z₁, z₂` is in `T`. Take `C = T ∩ S`. `Sᶜ ⊆
T` (by `hp`), so `Sᶜ ∪ (T ∩ S) = T` (`Finset.ext`, case on `j ∈ S`). `C` contains the `zᵢ` in
`T`, and misses the other (which is in `S`), so `C ≠ S`. -/
theorem witness42 {S : Finset (Fin 6)} {z₁ z₂ p₁ p₂ : Fin 6} (hp : ∀ j, j ∉ S ↔ j = p₁ ∨ j = p₂)
    (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S) (T : Finset (Fin 6))
    (h0 : vec42 (idx42 z₁ z₂ p₁ p₂ T) 0 ≠ 0) (h1 : vec42 (idx42 z₁ z₂ p₁ p₂ T) 1 = 1)
    (h2 : vec42 (idx42 z₁ z₂ p₁ p₂ T) 2 = 1) :
    ∃ C ⊆ S, C.Nonempty ∧ C ≠ S ∧ Sᶜ ∪ C = T := by
  have key : p₁ ∈ T ∧ p₂ ∈ T ∧ ((z₁ ∈ T ∧ z₂ ∉ T) ∨ (z₂ ∈ T ∧ z₁ ∉ T)) := by
    by_cases a1 : z₁ ∈ T <;> by_cases a2 : z₂ ∈ T <;> by_cases b1 : p₁ ∈ T <;>
      by_cases b2 : p₂ ∈ T <;> simp [vec42, idx42, a1, a2, b1, b2] at h0 h1 h2 ⊢
  obtain ⟨hb1, hb2, hz⟩ := key
  have hn1 : p₁ ∉ S := (hp p₁).2 (Or.inl rfl)
  have hn2 : p₂ ∉ S := (hp p₂).2 (Or.inr rfl)
  refine ⟨T ∩ S, inter_subset_right, ?_, ?_, ?_⟩
  · rcases hz with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact ⟨z₁, mem_inter.2 ⟨ha, hz₁⟩⟩
    · exact ⟨z₂, mem_inter.2 ⟨ha, hz₂⟩⟩
  · intro heq
    rcases hz with ⟨_, hb⟩ | ⟨_, hb⟩
    · have hm : z₂ ∈ T ∩ S := by rw [heq]; exact hz₂
      exact hb (mem_inter.1 hm).1
    · have hm : z₁ ∈ T ∩ S := by rw [heq]; exact hz₁
      exact hb (mem_inter.1 hm).1
  · ext j
    simp only [mem_union, mem_compl, mem_inter]
    constructor
    · rintro (hj | ⟨hjT, _⟩)
      · rcases (hp j).1 hj with rfl | rfl
        · exact hb1
        · exact hb2
      · exact hjT
    · intro hjT
      by_cases hjS : j ∈ S
      · exact Or.inr ⟨hjT, hjS⟩
      · exact Or.inl hjS

end CarrierSkel
