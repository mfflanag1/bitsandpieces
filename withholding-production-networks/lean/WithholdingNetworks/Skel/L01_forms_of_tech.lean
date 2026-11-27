import WithholdingNetworks.Skel.DefsForms

/-!
# Lemma L01: `forms_of_tech`

Group: forms. Difficulty guess: easy. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Every min-linear technology has an enumeration of its forms (the priority order).

**Proof hint.** Use `e := τ.V.equivFin.symm` and `w k := (e k : Fin d → ℝ)`; `K = τ.V.card`, `pos` from `τ.ne.card_pos`. Then `φ.toTech.V = univ.image w = τ.V` (`Finset.ext`, surjectivity of `e`), so `Fm φ x = F τ x` by `Finset.inf'_congr` (unfold `Fm`, `F`). `φ.w k ∈ τ.V` is `(e k).2`. -/
theorem forms_of_tech {d : ℕ} (τ : Tech d) :
    ∃ φ : Forms d, φ.K = τ.V.card ∧ (∀ x, Fm φ x = F τ x) ∧ ∀ k, φ.w k ∈ τ.V := by
  classical
  let e := τ.V.equivFin.symm
  let φ : Forms d := ⟨τ.V.card, fun k => (e k : Fin d → ℝ), τ.ne.card_pos,
    fun k i => τ.nonneg _ (e k).2 i⟩
  have hV : φ.toTech.V = τ.V := by
    ext w
    constructor
    · intro hw
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hw
      exact (e k).2
    · intro hw
      exact Finset.mem_image.mpr ⟨e.symm ⟨w, hw⟩, Finset.mem_univ _,
        by show ((e (e.symm ⟨w, hw⟩) : τ.V) : Fin d → ℝ) = w; rw [Equiv.apply_symm_apply]⟩
  have hF : ∀ x, Fm φ x = F τ x := by
    intro x
    apply le_antisymm
    · obtain ⟨w, hw, h⟩ := exists_F_eq τ x
      have hwφ : w ∈ φ.toTech.V := by rw [hV]; exact hw
      rw [h]
      exact F_le φ.toTech (x := x) hwφ
    · obtain ⟨w, hw, h⟩ := exists_F_eq φ.toTech x
      have hwτ : w ∈ τ.V := by rw [← hV]; exact hw
      calc F τ x ≤ dot w x := F_le τ (x := x) hwτ
        _ = Fm φ x := h.symm
  exact ⟨φ, rfl, hF, fun k => (e k).2⟩

end Withholding.Skel
