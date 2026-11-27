import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP

/-!
# Lemma L111: `c_exists`

Group: wp. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Existence of `c ∈ (1/2, 1)` with `c(2 - e^{-1/c}) = 1` (paper l. 712–716).

**Proof hint.** `hW` is continuous on `[1/2, 1]` (`ContinuousOn.mul`, `Real.continuous_exp`, `continuousOn_inv₀`). `hW(1/2) = 1 - e^{-2}/2 < 1` and `hW(1) = 2 - e^{-1} > 1` (`Real.exp_pos`, `Real.exp_neg`, `Real.exp_one_gt_d9`). Intermediate value theorem (`intermediate_value_Ioo`). -/
theorem c_exists : ∃ c ∈ Set.Ioo (1 / 2 : ℝ) 1, hW c = 1 := by
  have hc : ContinuousOn hW (Set.Icc (1 / 2 : ℝ) 1) := by
    intro x hx
    have hx0 : x ≠ 0 := (by linarith [hx.1] : (0 : ℝ) < x).ne'
    apply ContinuousAt.continuousWithinAt
    unfold hW
    exact continuousAt_id.mul (continuousAt_const.sub
      ((Real.continuous_exp.continuousAt).comp (continuousAt_const.div continuousAt_id hx0)))
  have hA : hW (1 / 2) < 1 := by
    unfold hW
    have : 0 < Real.exp (-1 / (1 / 2 : ℝ)) := Real.exp_pos _
    linarith
  have hB : 1 < hW 1 := by
    unfold hW
    have h1 : 1 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have h2 : Real.exp (-1 / 1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add]
      norm_num
    have h3 : 0 < Real.exp (-1 / 1) := Real.exp_pos _
    nlinarith
  obtain ⟨c, hc', hcv⟩ := intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 1) hc ⟨hA, hB⟩
  exact ⟨c, hc', hcv⟩

end Withholding.Skel
