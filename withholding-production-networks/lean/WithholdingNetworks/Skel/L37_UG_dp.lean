import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsFd
import WithholdingNetworks.Skel.L36_UG_wp

/-!
# Lemma L37: `UG_dp`

Group: fd. Difficulty guess: easy. Uses: `UG_wp` (L36_UG_wp).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Prop. 4.5: `U_i` is nondecreasing in the owner's own bundle.

**Proof hint.** Apply `UG_wp` with `δ = b i - a` (`b i - (b i - a) = a`, `sub_sub_cancel`) and `G δ ≥ 0` (`hG.nonneg`). -/
theorem UG_dp {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {G : (Fin d → ℝ) → ℝ}
    (hG : IsFd G) {b : ι → Fin d → ℝ} (hb : Nonneg b) (i : ι) (a : Fin d → ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b i) : UG G (Function.update b i a) i ≤ UG G b i := by
  have h := UG_wp hG hb i (b i - a) (sub_nonneg.mpr hab) (sub_le_self _ ha)
  have hpos := hG.nonneg (b i - a) (sub_nonneg.mpr hab)
  rw [sub_sub_cancel] at h
  linarith

end Withholding.Skel
