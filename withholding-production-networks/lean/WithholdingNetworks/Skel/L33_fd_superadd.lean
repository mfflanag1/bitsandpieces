import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsFd

/-!
# Lemma L33: `fd_superadd`

Group: fd. Difficulty guess: easy. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Eq. (`superadditive`): `F(x+y) = 2F((x+y)/2) ≥ F(x) + F(y)` on the orthant.

**Proof hint.** Concavity at the midpoint: `hG.concave.2` with weights `1/2, 1/2` gives `(1/2)G x + (1/2)G y ≤ G ((1/2)•x + (1/2)•y)`; homogeneity with `c = 2`: `G(x+y) = G(2•((1/2)•x+(1/2)•y)) = 2·G(..)`. Points are in `Set.Ici 0`. -/
theorem fd_superadd {d : ℕ} {G : (Fin d → ℝ) → ℝ} (hG : IsFd G) (x y : Fin d → ℝ) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : G x + G y ≤ G (x + y) := by
  have hxy : x + y = (2:ℝ) • ((1/2:ℝ) • x + (1/2:ℝ) • y) := by
    rw [smul_add, smul_smul, smul_smul]; norm_num
  have hnn : 0 ≤ (1/2:ℝ) • x + (1/2:ℝ) • y :=
    add_nonneg (smul_nonneg (by norm_num) hx) (smul_nonneg (by norm_num) hy)
  have hc := hG.concave.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hh := hG.homog 2 (by norm_num) _ hnn
  rw [← hxy] at hh
  simp only [smul_eq_mul] at hc
  linarith

end Withholding.Skel
