import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP

/-!
# Lemma L93: `sym_swapRes`

Group: wp. Difficulty guess: easy. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- A symmetric rule treats two resources with equal counts alike at a binary profile.

**Proof hint.** `g = Equiv.prodCongr (Equiv.swap j j') (Equiv.refl _)` is in `resPerm` (`σ = swap j j'`) and fixes `binP c` because `c j = c j'` (`Equiv.swap_apply_def`, case split). Apply `hy g` at `(j, o)`. -/
theorem sym_swapRes {n n0 : ℕ} (y : (WOwner n n0 → ℝ) → WOwner n n0 → ℝ) (hy : IsSym y)
    (c : Fin (n + 2) → ℕ) (j j' : Fin (n + 2)) (hc : c j = c j') (o : Fin n0) :
    y (binP c) (j, o) = y (binP c) (j', o) := by
  have hg : (Equiv.prodCongr (Equiv.swap j j') (Equiv.refl (Fin n0)) : Equiv.Perm (WOwner n n0))
      ∈ resPerm n n0 :=
    ⟨Equiv.swap j j', fun x => by simp⟩
  have hc' : ∀ a, c (Equiv.swap j j' a) = c a := by
    intro a
    by_cases ha : a = j
    · rw [ha, Equiv.swap_apply_left, hc]
    · by_cases hb : a = j'
      · rw [hb, Equiv.swap_apply_right, hc]
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  have hfix : actP (Equiv.prodCongr (Equiv.swap j j') (Equiv.refl (Fin n0)) : Equiv.Perm (WOwner n n0))
      (binP c) = binP c := by
    funext x
    obtain ⟨a, p⟩ := x
    show binP c ((Equiv.prodCongr (Equiv.swap j j') (Equiv.refl (Fin n0)) :
      Equiv.Perm (WOwner n n0))⁻¹ (a, p)) = binP c (a, p)
    have e : (Equiv.prodCongr (Equiv.swap j j') (Equiv.refl (Fin n0)) :
        Equiv.Perm (WOwner n n0))⁻¹ (a, p) = (Equiv.swap j j' a, p) := by simp
    rw [e]
    simp only [binP]
    rw [hc']
  have key := hy _ hg (binP c) (j, o)
  have e2 : (Equiv.prodCongr (Equiv.swap j j') (Equiv.refl (Fin n0)) :
      Equiv.Perm (WOwner n n0)) (j, o) = (j', o) := by simp
  rw [hfix, e2] at key
  exact key.symm

end Withholding.Skel
