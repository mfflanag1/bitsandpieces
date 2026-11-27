import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsFd

/-!
# Lemma L32: `fd_zero`

Group: fd. Difficulty guess: easy. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- `F(0) = 0` for `F ∈ 𝔉_d` (paper l. 382).

**Proof hint.** `homog 2`: `G (2 • 0) = 2 * G 0` and `2 • 0 = 0` (`smul_zero`), so `G 0 = 2 G 0`; `linarith`. -/
theorem fd_zero {d : ℕ} {G : (Fin d → ℝ) → ℝ} (hG : IsFd G) : G 0 = 0 := by
  have h := hG.homog 2 (by norm_num) 0 le_rfl
  rw [smul_zero] at h
  linarith

end Withholding.Skel
