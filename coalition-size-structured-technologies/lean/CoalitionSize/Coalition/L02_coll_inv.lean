import CoalitionSize.Coalition.Defs
import CoalitionSize.Coalition.L01_coll_perm

/-!
# Coalition skeleton lemma L02: `coll_inv`

Group: geom. Difficulty guess: easy. Uses: coll_perm.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L02_coll_inv.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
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
