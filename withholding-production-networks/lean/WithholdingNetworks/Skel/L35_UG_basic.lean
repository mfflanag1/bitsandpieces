import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsFd

/-!
# Lemma L35: `UG_basic`

Group: fd. Difficulty guess: easy. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Prop. 4.5: `0 ≤ U_i ≤ T`.

**Proof hint.** `agg b - b i ≥ 0` (`agg_sub_nonneg`) and `≤ agg b`; `hG.mono` gives `U_i ≥ 0`, `hG.nonneg` gives `U_i ≤ G(agg b)`. -/
theorem UG_basic {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {G : (Fin d → ℝ) → ℝ}
    (hG : IsFd G) {b : ι → Fin d → ℝ} (hb : Nonneg b) (i : ι) :
    0 ≤ UG G b i ∧ UG G b i ≤ G (agg b) := by
  have h0 : (0 : Fin d → ℝ) ≤ agg b - b i := agg_sub_nonneg hb i
  have h1 : agg b - b i ≤ agg b := fun e => sub_le_self _ (hb i e)
  have g0 := hG.nonneg _ h0
  have g1 := hG.mono _ _ h0 h1
  unfold UG
  constructor <;> linarith

end Withholding.Skel
