import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsHier

/-!
# Lemma L60: `exp_neg_one_le`

Group: table. Difficulty guess: easy. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- `e^{-1} ≤ 0.36788` (used in the Table 2 certificates).

**Proof hint.** `Real.exp_neg`, `Real.exp_one_gt_d9` (`2.7182818283 < e`), `inv_le_of_inv_le₀`/`div` arithmetic; `norm_num`. -/
theorem exp_neg_one_le : Real.exp (-1) ≤ 36788 / 100000 := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos 1)]
  linarith [Real.exp_one_gt_d9]

end Withholding.Skel
