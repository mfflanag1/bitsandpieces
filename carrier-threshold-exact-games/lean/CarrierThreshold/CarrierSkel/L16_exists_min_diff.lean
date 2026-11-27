import CarrierThreshold.CarrierSkel.DefsCommon

/-!
# Lemma L16: `exists_min_diff`

Group: game. Difficulty guess: easy. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- `γ_S(ψ)` is attained: some nonempty proper `C₀ ⊂ S` minimises the carrier difference (note.md l.
17–19).

**Proof hint.** Let `F = S.powerset.filter (fun C => C.Nonempty ∧ C ≠ S)`. It is nonempty: pick `i ∈ S`
(`Finset.card_pos`), then `{i} ∈ F` since `({i} : Finset _).card = 1 < 2 ≤ S.card`.
`Finset.exists_min_image F (fun C => slack w ψ (Sᶜ ∪ C) - slack w ψ C)`; unpack membership with
`Finset.mem_filter`, `Finset.mem_powerset`. -/
theorem exists_min_diff {n : ℕ} (w : Finset (Fin n) → ℝ) (ψ : Fin n → ℝ) {S : Finset (Fin n)}
    (hS2 : 2 ≤ S.card) :
    ∃ C₀ ⊆ S, C₀.Nonempty ∧ C₀ ≠ S ∧ ∀ C ⊆ S, C.Nonempty → C ≠ S →
      slack w ψ (Sᶜ ∪ C₀) - slack w ψ C₀ ≤ slack w ψ (Sᶜ ∪ C) - slack w ψ C := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi⟩ := hSne
  have hne : (S.powerset.filter (fun C => C.Nonempty ∧ C ≠ S)).Nonempty := by
    refine ⟨{i}, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.singleton_subset_iff.mpr hi, Finset.singleton_nonempty i, ?_⟩
    intro h
    rw [← h, Finset.card_singleton] at hS2
    omega
  obtain ⟨C₀, hC₀, hmin⟩ :=
    Finset.exists_min_image _ (fun C => slack w ψ (Sᶜ ∪ C) - slack w ψ C) hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hC₀
  refine ⟨C₀, hC₀.1, hC₀.2.1, hC₀.2.2, fun C hCS hCne hCS' => hmin C ?_⟩
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hCS, hCne, hCS'⟩

end CarrierSkel
