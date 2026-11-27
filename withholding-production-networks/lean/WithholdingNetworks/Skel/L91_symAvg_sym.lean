import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP

/-!
# Lemma L91: `symAvg_sym`

Group: wp. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- The averaged rule is invariant under `resPerm`.

**Proof hint.** `symAvg y (actP h b) (h o) = (1/|G|) Σ_g y (actP g (actP h b)) (g (h o))`; `actP g (actP h b) = actP (g*h) b` (`funext`, `mul_inv_rev`), and reindex `g ↦ g * h` (`Fintype.sum_equiv (Equiv.mulRight ⟨h, hh⟩)`). -/
theorem symAvg_sym {n n0 : ℕ} (y : (WOwner n n0 → ℝ) → WOwner n n0 → ℝ) : IsSym (symAvg y) := by
  intro h hh b o
  simp only [symAvg]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight (⟨h, hh⟩ : resPerm n n0)) _ _ ?_
  intro k
  have ha : actP (k : Equiv.Perm (WOwner n n0)) (actP h b)
      = actP ((k : Equiv.Perm (WOwner n n0)) * h) b := by
    funext o'
    simp [actP, mul_inv_rev, Equiv.Perm.mul_apply]
  have hk : ((Equiv.mulRight (⟨h, hh⟩ : resPerm n n0)) k : Equiv.Perm (WOwner n n0))
      = (k : Equiv.Perm (WOwner n n0)) * h := rfl
  rw [hk, ← ha]
  rfl

end Withholding.Skel
