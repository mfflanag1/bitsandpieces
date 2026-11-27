import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP

/-!
# Lemma L106: `harmonic_log`

Group: wp. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- `Σ_{t=1}^s t/(N+t) ≤ s - N log((N+s+1)/(N+1))`.

**Proof hint.** `t/(N+t) = 1 - N/(N+t)`, and `1/(N+t) ≥ log((N+t+1)/(N+t))` (`Real.log_le_sub_one_of_pos`, or `Real.add_one_le_exp` with `log(1+u) ≤ u`). The logs telescope: `Σ_{t=1}^s log((N+t+1)/(N+t)) = log((N+s+1)/(N+1))` (`Real.log_div`, `Finset.sum_range_succ`/induction on `s`). -/
theorem harmonic_log (N s : ℕ) (hN : 1 ≤ N) :
    ∑ t ∈ Icc 1 s, (t : ℝ) / (N + t) ≤ s - N * Real.log ((N + s + 1) / (N + 1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ s + 1)]
    push_cast
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hp1 : (0 : ℝ) < (N : ℝ) + s + 1 := by positivity
    have hp2 : (0 : ℝ) < (N : ℝ) + s + 2 := by positivity
    have hq : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hL2 : Real.log (((N : ℝ) + s + 2) / ((N : ℝ) + s + 1)) ≤ 1 / ((N : ℝ) + s + 1) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hp2 hp1)
      have e : ((N : ℝ) + s + 2) / ((N : ℝ) + s + 1) - 1 = 1 / ((N : ℝ) + s + 1) := by
        field_simp; ring
      linarith
    have hA : ((s : ℝ) + 1) / ((N : ℝ) + ((s : ℝ) + 1))
        ≤ 1 - N * Real.log (((N : ℝ) + s + 2) / ((N : ℝ) + s + 1)) := by
      have e : ((s : ℝ) + 1) / ((N : ℝ) + ((s : ℝ) + 1)) = 1 - (N : ℝ) * (1 / ((N : ℝ) + s + 1)) := by
        field_simp; ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ N)
      linarith
    have e1 : ((N : ℝ) + ((s : ℝ) + 1) + 1) / ((N : ℝ) + 1)
        = ((N : ℝ) + s + 2) / ((N : ℝ) + s + 1) * (((N : ℝ) + s + 1) / ((N : ℝ) + 1)) := by
      field_simp; ring
    rw [e1, Real.log_mul (by positivity) (by positivity)]
    linarith

end Withholding.Skel
