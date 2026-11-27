import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsFd
import WithholdingNetworks.Skel.L33_fd_superadd

/-!
# Lemma L36: `UG_wp`

Group: fd. Difficulty guess: easy. Uses: `fd_superadd` (L33_fd_superadd).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Prop. 4.5: `U` is withholding-proof for single owners (eq. `wp`, `s = 1`).

**Proof hint.** Paper l. 1043–1045. `agg_update`, `agg_update'`: the subtracted term is unchanged and the new aggregate is `agg b - δ`. `fd_superadd` at `x = agg b - δ = (agg b - b i) + (b i - δ) ≥ 0`, `y = δ ≥ 0` gives `G(agg b - δ) + G δ ≤ G(agg b)`. -/
theorem UG_wp {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {G : (Fin d → ℝ) → ℝ}
    (hG : IsFd G) {b : ι → Fin d → ℝ} (hb : Nonneg b) (i : ι) (δ : Fin d → ℝ) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ b i) :
    UG G (Function.update b i (b i - δ)) i + G δ ≤ UG G b i := by
  have hx : (0 : Fin d → ℝ) ≤ (agg b - b i) + (b i - δ) :=
    add_nonneg (agg_sub_nonneg hb i) (sub_nonneg.mpr hδ)
  have hs := fd_superadd hG ((agg b - b i) + (b i - δ)) δ hx hδ0
  have e : (agg b - b i) + (b i - δ) + δ = agg b := by abel
  rw [e] at hs
  unfold UG
  rw [agg_update, agg_update']
  linarith

end Withholding.Skel
