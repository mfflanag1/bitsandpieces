import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP

/-!
# Lemma L110: `hW_strictMono`

Group: wp. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- `h(x) = x(2 - e^{-1/x})` is strictly increasing on `(0,∞)` (paper l. 712–716: `h'(x) = 2 - e^{-1/x}(1+1/x) > 1`).

**Proof hint.** `strictMonoOn_of_deriv_pos (convex_Ioi 0)` with continuity on `Ioi 0` and derivative `2 - e^{-1/x} - e^{-1/x}/x` (`HasDerivAt` of `exp ∘ (-1/x)`). Positivity: `e^{-u}(1+u) < 1 + ... ` i.e. `(1+u) < e^u` for `u = 1/x > 0` (`Real.add_one_lt_exp`), so the derivative is `> 1 > 0`. -/
theorem hW_strictMono : StrictMonoOn hW (Set.Ioi 0) := by
  have hderiv : ∀ x : ℝ, 0 < x →
      HasDerivAt hW (2 - Real.exp (-1 / x) - Real.exp (-1 / x) * (1 / x)) x := by
    intro x hx
    have e1 : (fun y : ℝ => -1 / y) = fun y => -1 * y⁻¹ := by
      funext y
      rw [div_eq_mul_inv]
    have h1 : HasDerivAt (fun y : ℝ => -1 / y) (1 / x ^ 2) x := by
      rw [e1]
      exact ((hasDerivAt_inv hx.ne').const_mul (-1 : ℝ)).congr_deriv (by ring)
    have h2 := (hasDerivAt_const x (2 : ℝ)).sub h1.exp
    have h3 := (hasDerivAt_id' x).mul h2
    refine (show HasDerivAt (fun y : ℝ => y * (2 - Real.exp (-1 / y))) _ x from h3).congr_deriv ?_
    simp only [Pi.sub_apply]
    generalize Real.exp (-1 / x) = E
    have hx0 : x ≠ 0 := hx.ne'
    have k : x * (1 / x ^ 2) = 1 / x := by
      field_simp
    have k2 : E * (x * (1 / x ^ 2)) = E * (1 / x) := by rw [k]
    linarith [k2]
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx' : (0 : ℝ) < x := hx
    rw [(hderiv x hx').deriv]
    have hu : 0 < 1 / x := by positivity
    have hE : Real.exp (-1 / x) * Real.exp (1 / x) = 1 := by
      rw [← Real.exp_add, show -1 / x + 1 / x = 0 by ring, Real.exp_zero]
    have hlt : 1 / x + 1 < Real.exp (1 / x) := Real.add_one_lt_exp hu.ne'
    have hE0 := Real.exp_pos (-1 / x)
    have hm := mul_lt_mul_of_pos_left hlt hE0
    have hb : Real.exp (-1 / x) * (1 + 1 / x) < 1 := by linarith
    linarith

end Withholding.Skel
