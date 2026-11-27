import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP

/-!
# Lemma L109: `D_bound`

Group: wp. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- End of Lemma B.3 (paper l. 1745–1752): the maximum of the lower bound occurs at `t = 1 - e^{-1/D}`, giving `D(2 - e^{-1/D}) ≥ 1`.

**Proof hint.** `D > 0`: if `D = 0` the inequality reads `x ≤ 0`, false at `x = 1`. Put `x = e^{1/D} - 1 > 0` (`Real.add_one_lt_exp`), so `log(1+x) = 1/D` (`Real.log_exp`): `(1-D)(e^{1/D}-1) + 1 ≤ D e^{1/D}`. Multiply by `e^{-1/D}` (`Real.exp_neg`): `1 - 2D + D e^{-1/D} ≤ 0`, i.e. `hW D ≥ 1` (unfold `hW`; `-1/D = -(1/D)`). -/
theorem D_bound (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ x : ℝ, 0 < x → (1 - D) * x + D * Real.log (1 + x) ≤ D * (1 + x)) :
    0 < D ∧ 1 ≤ hW D := by
  have hD0 : 0 < D := by
    rcases hD.lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      have h1 := h 1 one_pos
      rw [← h0] at h1
      norm_num at h1
  have hpos : 0 < 1 / D := by positivity
  have he1 : 1 / D + 1 < Real.exp (1 / D) := Real.add_one_lt_exp hpos.ne'
  have hx : 0 < Real.exp (1 / D) - 1 := by linarith
  have hlog : Real.log (1 + (Real.exp (1 / D) - 1)) = 1 / D := by
    rw [show 1 + (Real.exp (1 / D) - 1) = Real.exp (1 / D) by ring, Real.log_exp]
  have hk := h (Real.exp (1 / D) - 1) hx
  rw [hlog] at hk
  have hDD : D * (1 / D) = 1 := by field_simp
  have hk' : (1 - D) * (Real.exp (1 / D) - 1) + 1 ≤ D * Real.exp (1 / D) := by
    nlinarith [hk, hDD]
  have hwe : Real.exp (-1 / D) * Real.exp (1 / D) = 1 := by
    rw [← Real.exp_add, show -1 / D + 1 / D = 0 by ring, Real.exp_zero]
  have hw0 : 0 < Real.exp (-1 / D) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hk' hw0.le
  have h3 : Real.exp (-1 / D) * Real.exp (1 / D) * D = D := by rw [hwe, one_mul]
  refine ⟨hD0, ?_⟩
  unfold hW
  nlinarith [hmul, hwe, h3]

end Withholding.Skel
