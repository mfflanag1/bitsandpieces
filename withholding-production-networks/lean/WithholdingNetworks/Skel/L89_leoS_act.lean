import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP

/-!
# Lemma L89: `leoS_act`

Group: wp. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- The Leontief worth is invariant under the relabellings in `resPerm`.

**Proof hint.** With `(g o).1 = σ o.1`, the resource-`j` sum of `actP g b` over `S.map g` equals the resource-`σ⁻¹ j` sum of `b` over `S` (`Finset.sum_map`, `Finset.sum_filter`, `actP`, `Equiv.Perm.inv_apply_self`). The minimum over `j` is invariant under the permutation `σ` (`Finset.inf'` reindexing as in `FiniteObstruction.leontief_perm`: `le_antisymm` with `le_inf'`/`inf'_le`). -/
theorem leoS_act {n n0 : ℕ} (g : Equiv.Perm (WOwner n n0)) (hg : g ∈ resPerm n n0)
    (b : WOwner n n0 → ℝ) (S : Finset (WOwner n n0)) :
    leoS (actP g b) (S.map g.toEmbedding) = leoS b S := by
  obtain ⟨σ, hσ⟩ := hg
  have key : ∀ j : Fin (n + 2),
      ∑ o ∈ (S.map g.toEmbedding).filter (fun o => o.1 = j), actP g b o
        = ∑ o ∈ S.filter (fun o => o.1 = σ⁻¹ j), b o := by
    intro j
    rw [Finset.sum_filter, Finset.sum_map, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro o _
    have h1 : ((g : Equiv.Perm (WOwner n n0)) o).1 = j ↔ o.1 = σ⁻¹ j := by
      rw [hσ o, Equiv.Perm.eq_inv_iff_eq]
    show (if ((g : Equiv.Perm (WOwner n n0)) o).1 = j then actP g b (g o) else 0)
      = (if o.1 = σ⁻¹ j then b o else 0)
    by_cases hc : o.1 = σ⁻¹ j
    · rw [if_pos (h1.mpr hc), if_pos hc]
      simp [actP]
    · rw [if_neg (fun h' => hc (h1.mp h')), if_neg hc]
  unfold leoS
  simp only [key]
  apply le_antisymm
  · apply Finset.le_inf'
    intro j _
    have := Finset.inf'_le (fun j : Fin (n + 2) => ∑ o ∈ S.filter (fun o => o.1 = σ⁻¹ j), b o)
      (Finset.mem_univ (σ j))
    simpa using this
  · apply Finset.le_inf'
    intro j _
    exact Finset.inf'_le (fun j : Fin (n + 2) => ∑ o ∈ S.filter (fun o => o.1 = j), b o)
      (Finset.mem_univ (σ⁻¹ j))

end Withholding.Skel
