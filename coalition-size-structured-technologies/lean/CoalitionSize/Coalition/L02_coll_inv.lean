import CoalitionSize.Coalition.Defs
import CoalitionSize.Coalition.L01_coll_perm

/-!
# Coalition skeleton lemma L02: `coll_inv`

-/

namespace Coalition

open Finset Filter Topology

/-- The inverse of a collineation is a collineation.

**Proof hint.** Get `π` from `coll_perm hg`. For a line `l` take `l' = π.symm l`: `onLine (π.symm l) (g⁻¹ r) = onLine (π (π.symm l)) (g (g⁻¹ r)) = onLine l r` by `(hπ _ _).symm` and `Equiv.apply_symm_apply`, `Equiv.Perm.apply_inv_self`. -/
theorem coll_inv {g : Equiv.Perm (Fin 7)} (hg : FanoK3.IsColl g) : FanoK3.IsColl g⁻¹ := by
  obtain ⟨π, hπ⟩ := coll_perm hg
  intro l
  refine ⟨π.symm l, fun r => ?_⟩
  have h1 := hπ (π.symm l) (g⁻¹ r)
  have hgr : g (g⁻¹ r) = r := by simp
  rw [Equiv.apply_symm_apply, hgr] at h1
  exact h1.symm

end Coalition
