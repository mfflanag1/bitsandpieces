import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsPad

/-!
# Lemma L68: `padSet_facts`

Group: pad. Difficulty guess: easy. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- The padded target has the same size and stays proper.

**Proof hint.** `Finset.card_map`. If `padSet h S = univ`, every `Fin.castLE h i` lies in it, so every `i ∈ S`
(`Finset.mem_map`, `Fin.castLE_injective`), i.e. `S = univ` (`Finset.eq_univ_iff_forall`). -/
theorem padSet_facts {m n : ℕ} (h : m ≤ n) (S : Finset (Fin m)) :
    (padSet h S).card = S.card ∧ (S ≠ univ → padSet h S ≠ univ) := by
  constructor
  · unfold padSet
    exact Finset.card_map _
  · intro hS heq
    apply hS
    rw [Finset.eq_univ_iff_forall]
    intro i
    have hmi : Fin.castLE h i ∈ padSet h S := by
      rw [heq]
      exact mem_univ _
    unfold padSet at hmi
    obtain ⟨j, hj, he⟩ := Finset.mem_map.1 hmi
    have hji : j = i := Fin.castLE_injective h he
    rw [← hji]
    exact hj

end CarrierSkel
