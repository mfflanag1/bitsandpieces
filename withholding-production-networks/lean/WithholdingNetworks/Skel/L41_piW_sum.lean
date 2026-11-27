import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsHier

/-!
# Lemma L41: `piW_sum`

Group: hier. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- The per-resource weights are a probability distribution on high sets.

**Proof hint.** `ph ≥ 0` (`lam > 0`, `Zsum > 0`), `choose > 0` since `|s| ≤ d0 < m`. Sum: group by cardinality (`Finset.sum_fiberwise`/`Finset.card_eq` via `Finset.powersetCard`): `#{s : |s| = h} = C(m,h)` (`Finset.card_powersetCard`, `Finset.powersetCard_univ`), so `Σ_s piW s = Σ_{h ≤ d0} C(m,h) p_h / C(m,h) = Σ_{h ≤ d0} p_h = 1` (`Zsum`, `sum_div`). -/
theorem piW_sum (d0 m : ℕ) (hm : d0 < m) (lam : ℝ) (hlam : 0 < lam) :
    (∀ s, 0 ≤ piW d0 m lam s) ∧ ∑ s : Finset (Fin m), piW d0 m lam s = 1 := by
  have hZ : 0 < Zsum d0 lam :=
    Finset.sum_pos (fun h _ => div_pos (pow_pos hlam h) (by exact_mod_cast Nat.factorial_pos h))
      ⟨0, by simp⟩
  have hph : ∀ h, 0 ≤ ph d0 lam h := fun h =>
    div_nonneg (div_nonneg (pow_nonneg hlam.le h) (Nat.cast_nonneg _)) hZ.le
  refine ⟨fun s => ?_, ?_⟩
  · unfold piW
    split_ifs
    · exact div_nonneg (hph _) (Nat.cast_nonneg _)
    · exact le_refl 0
  · set g : ℕ → ℝ := fun h => if h ≤ d0 then ph d0 lam h / ((m.choose h : ℕ) : ℝ) else 0 with hg
    have h1 : ∑ s : Finset (Fin m), piW d0 m lam s =
        ∑ t ∈ (univ : Finset (Fin m)).powerset, g t.card := by
      rw [Finset.powerset_univ]
      exact Finset.sum_congr rfl fun t _ => rfl
    have hsub : range (d0 + 1) ⊆ range (m + 1) :=
      fun x hx => Finset.mem_range.2 (by have := Finset.mem_range.1 hx; omega)
    have hzero : ∀ h ∈ range (m + 1), h ∉ range (d0 + 1) → m.choose h • g h = 0 := by
      intro h _ hh
      have : ¬ h ≤ d0 := fun h' => hh (Finset.mem_range.2 (by have := h'; omega))
      simp [hg, this]
    have h2 : ∑ h ∈ range (m + 1), m.choose h • g h = ∑ h ∈ range (d0 + 1), ph d0 lam h := by
      rw [← Finset.sum_subset hsub hzero]
      refine Finset.sum_congr rfl fun h hh => ?_
      have hh' : h ≤ d0 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hh)
      have hc : ((m.choose h : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega)).ne'
      simp only [hg, if_pos hh', nsmul_eq_mul]
      field_simp
    rw [h1, Finset.sum_powerset_apply_card, Finset.card_univ, Fintype.card_fin, h2]
    unfold ph
    rw [← Finset.sum_div]
    unfold Zsum
    exact div_self hZ.ne'

end Withholding.Skel
