import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP

/-!
# Lemma L92: `sym_within`

Group: wp. Difficulty guess: easy. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- A symmetric rule pays all reporting owners of a resource the same at a binary profile.

**Proof hint.** The transposition `g = Equiv.swap (j,o) (j,o')` is in `resPerm` (`σ = 1`) and fixes `binP c` (`actP`, `Equiv.swap_apply_def`; both owners report `1`). Apply `hy g` at `(j, o)`. -/
theorem sym_within {n n0 : ℕ} (y : (WOwner n n0 → ℝ) → WOwner n n0 → ℝ) (hy : IsSym y)
    (c : Fin (n + 2) → ℕ) (j : Fin (n + 2)) (o o' : Fin n0) (ho : o.val < c j)
    (ho' : o'.val < c j) : y (binP c) (j, o) = y (binP c) (j, o') := by
  have hg : (Equiv.swap (j, o) (j, o') : Equiv.Perm (WOwner n n0)) ∈ resPerm n n0 := by
    refine ⟨1, fun x => ?_⟩
    simp only [Equiv.Perm.one_apply, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · subst h1
      rfl
    · subst h2
      rfl
    · rfl
  have hfix : actP (Equiv.swap (j, o) (j, o') : Equiv.Perm (WOwner n n0)) (binP c) = binP c := by
    funext x
    show binP c ((Equiv.swap (j, o) (j, o') : Equiv.Perm (WOwner n n0))⁻¹ x) = binP c x
    simp only [Equiv.swap_inv, Equiv.swap_apply_def, binP]
    split_ifs <;> simp_all
  have key := hy _ hg (binP c) (j, o)
  rw [hfix, Equiv.swap_apply_left] at key
  exact key.symm

end Withholding.Skel
