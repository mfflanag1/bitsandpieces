import CoalitionSize.Coalition.Defs
import CoalitionSize.Coalition.L02_coll_inv
import CoalitionSize.Coalition.L09_F_perm_le

/-!
# Coalition skeleton lemma L10: `F_perm`

Group: geom. Difficulty guess: easy. Uses: coll_inv, F_perm_le.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L10_F_perm.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- The technology is invariant under collineations: `F(c ∘ g⁻¹) = F(c)`.

**Proof hint.** `le_antisymm`: `≥` is `F_perm_le hg hc`. For `≤` apply `F_perm_le (coll_inv hg)` to `c' = fun r => c (g.symm r)` (nonnegative); `(g⁻¹).symm r = g r` (`Equiv.Perm.inv_def`, `Equiv.symm_symm`), and `g.symm (g r) = r`, so the right side is `F c` (`funext`/`simp`). -/
theorem F_perm {g : Equiv.Perm (Fin 7)} (hg : FanoK3.IsColl g) {c : Fin 7 → ℝ}
    (hc : ∀ r, 0 ≤ c r) : F (fun r => c (g.symm r)) = F c := by
  apply le_antisymm
  · have h := F_perm_le (coll_inv hg) (c := fun r => c (g.symm r)) (fun r => hc _)
    have e : (fun r => c (g.symm (g⁻¹.symm r))) = c := by
      funext r
      simp [Equiv.Perm.inv_def]
    exact h.trans (le_of_eq (congrArg F e))
  · exact F_perm_le hg hc

end Coalition
