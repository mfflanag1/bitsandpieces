import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsFd

/-!
# Lemma L34: `fd_tech`

Group: fd. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Min-linear technologies belong to `𝔉_d` (`𝔐_d ⊆ 𝔉_d`, paper l. 390).

**Proof hint.** Nonneg: `F_nonneg`; mono: `F_mono`; homogeneity: `F_smul` (`c > 0`). Concavity: for `a, b ≥ 0`, `a + b = 1`, `F(a•x + b•y) = min_w (a w·x + b w·y)` (`dot_add`, `dot_smul`) `≥ a F x + b F y` (`le_inf'` and `F_le`); convexity of `Set.Ici 0` is `convex_Ici`. -/
theorem fd_tech {d : ℕ} (τ : Tech d) : IsFd (F τ) := by
  refine ⟨fun x hx => F_nonneg τ hx, fun x y _ hxy => F_mono τ hxy, ?_,
    fun c hc x _ => F_smul τ hc.le x⟩
  refine ⟨convex_Ici 0, ?_⟩
  intro x _ y _ a b ha hb _
  obtain ⟨w, hw, h⟩ := exists_F_eq τ (a • x + b • y)
  have h1 := F_le τ (x := x) hw
  have h2 := F_le τ (x := y) hw
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  have h4 := mul_le_mul_of_nonneg_left h2 hb
  rw [smul_eq_mul, smul_eq_mul, h, dot_add, dot_smul, dot_smul]
  linarith

end Withholding.Skel
