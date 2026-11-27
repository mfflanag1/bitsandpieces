import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsCases
import CarrierThreshold.CarrierSkel.L37_zero_floor
import CarrierThreshold.CarrierSkel.L38_levels_data
import CarrierThreshold.CarrierSkel.L55_case33
import CarrierThreshold.CarrierSkel.L56_case42_two
import CarrierThreshold.CarrierSkel.L57_case42_one

/-!
# Lemma L58: `classify`

Group: cases. Difficulty guess: medium. Uses: `zero_floor` (L37_zero_floor), `levels_data` (L38_levels_data), `case33` (L55_case33), `case42_two` (L56_case42_two), `case42_one` (L57_case42_one).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Lemma 6 (note.md l. 98–100): every independent three-level certificate in the `(3,3)` or `(4,2)`
split contains a carrier coalition `Sᶜ ∪ C` of weight `≥ μ`.

**Proof hint.** Card 3: `(case33 …).elim`. Card 4: let `Z = S.filter (wt · = 0)`; `Z` is nonempty (`zero_floor`,
`S` nonempty) and `Z ⊆ S \ {q₁, q₂}` (`levels_data`: `wt qₜ > 0`), so `Z.card ≤ 2`
(`Finset.card_le_card`, `Finset.card_sdiff`). `Z.card = 1` → `case42_one`; `Z.card = 2` →
`case42_two`. -/
theorem classify {S : Finset (Fin 6)} {s : Finset (Fin 6) → ℝ} {γ μ : ℝ}
    {lam : Finset (Fin 6) → ℝ} {wt : Fin 6 → ℝ} (hS : S.card = 3 ∨ S.card = 4) (hs : ∀ T, 0 ≤ s T) (hγ : 0 < γ)
    (hc : IsCert S s γ μ lam wt) (hind : IndepCols S lam wt) (h3 : ThreeLevels S wt) :
    ∃ C ⊆ S, C.Nonempty ∧ C ≠ S ∧ μ ≤ lam (Sᶜ ∪ C) := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by rcases hS with h | h <;> rw [h] <;> norm_num)
  obtain ⟨_, hwt, _, _, _⟩ := id hc
  obtain ⟨z, hzS, hz0⟩ := zero_floor hind hSne
  obtain ⟨q₁, hq₁S, q₂, hq₂S, hq₁pos, hq₂pos, hq12⟩ := levels_data hwt h3
  rcases hS with h3c | h4c
  · exact (case33 h3c hs hγ hc hind h3).elim
  · have hqne : q₂ ≠ q₁ := fun h => hq12 (by rw [h])
    have hcard2 : ((S.erase q₁).erase q₂).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hqne, hq₂S⟩),
        Finset.card_erase_of_mem hq₁S, h4c]
    have hsub : S.filter (fun i => wt i = 0) ⊆ (S.erase q₁).erase q₂ := by
      intro j hj
      obtain ⟨hjS, hj0⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hjS⟩⟩
      · intro h
        rw [h] at hj0
        linarith
      · intro h
        rw [h] at hj0
        linarith
    have hZpos : 0 < (S.filter (fun i => wt i = 0)).card :=
      Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hzS, hz0⟩⟩
    have hZle := Finset.card_le_card hsub
    rw [hcard2] at hZle
    rcases (by omega : (S.filter (fun i => wt i = 0)).card = 1 ∨
        (S.filter (fun i => wt i = 0)).card = 2) with hZ1 | hZ2
    · exact (case42_one h4c hs hγ hc hind h3 hZ1).elim
    · exact case42_two h4c hs hγ hc hind h3 hZ2

end CarrierSkel
