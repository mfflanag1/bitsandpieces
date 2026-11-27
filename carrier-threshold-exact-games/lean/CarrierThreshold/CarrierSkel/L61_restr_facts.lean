import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsPad

/-!
# Lemma L61: `restr_facts`

Group: pad. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Bookkeeping for old players under null padding (note.md l. 71, 110).

**Proof hint.** `ext`, `restr`, `padSet`, `Finset.mem_filter`, `Finset.mem_map`, `Fin.castLEEmb_apply` (or
`Fin.coe_castLEEmb`), and injectivity `Fin.castLE_injective`/`Fin.castLE_inj`. For the last
part, every element of `C ⊆ padSet h S` is `Fin.castLE h i` with `i ∈ S`. -/
theorem restr_facts {m n : ℕ} (h : m ≤ n) :
    restr h (univ : Finset (Fin n)) = univ ∧ restr h (∅ : Finset (Fin n)) = ∅ ∧
      (∀ C : Finset (Fin m), restr h (padSet h C) = C) ∧
      (∀ (S : Finset (Fin m)) (T : Finset (Fin n)), restr h ((padSet h S)ᶜ ∪ T) = Sᶜ ∪ restr h T) ∧
      ∀ (S : Finset (Fin m)) (C : Finset (Fin n)), C ⊆ padSet h S →
        C = padSet h (restr h C) ∧ restr h C ⊆ S := by
  have hmem : ∀ (S : Finset (Fin m)) (i : Fin m), Fin.castLE h i ∈ padSet h S ↔ i ∈ S := by
    intro S i
    simp [padSet]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i; simp [restr]
  · ext i; simp [restr]
  · intro C; ext i; simp [restr, hmem]
  · intro S T; ext i; simp [restr, hmem]
  · intro S C hC
    have hC' : ∀ j ∈ C, ∃ i ∈ S, Fin.castLE h i = j := by
      intro j hj
      obtain ⟨i, hi, he⟩ := mem_map.1 (hC hj)
      exact ⟨i, hi, he⟩
    have hsub : restr h C ⊆ S := by
      intro i hi
      have hiC : Fin.castLE h i ∈ C := by simpa [restr] using hi
      obtain ⟨i', hi', he⟩ := hC' _ hiC
      rw [← Fin.castLE_injective h he]
      exact hi'
    refine ⟨?_, hsub⟩
    ext j
    constructor
    · intro hj
      obtain ⟨i, hi, rfl⟩ := hC' j hj
      exact (hmem _ i).2 (by simpa [restr] using hj)
    · intro hj
      obtain ⟨a, ha, he⟩ := mem_map.1 hj
      rw [← he]
      simpa [restr] using ha

end CarrierSkel
