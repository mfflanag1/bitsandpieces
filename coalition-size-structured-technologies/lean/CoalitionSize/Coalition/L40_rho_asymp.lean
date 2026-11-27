import CoalitionSize.Coalition.DefsLadder

/-!
# Coalition skeleton lemma L40: `rho_asymp`

Group: asym. Difficulty guess: hard. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L40_rho_asymp.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- `((s-1)/s)^{s-⌈s/2⌉} → e^{-1/2}`.

**Proof hint.** Write the term as `exp (n · log (1 - 1/s))` with `n = s - (s+1)/2` (`Real.exp_log`, `Real.log_pow`, `s ≥ 2`). Squeeze the exponent: `-n/(s-1) ≤ n log(1-1/s) ≤ -n/s` (`Real.log_le_sub_one_of_pos`, `Real.one_sub_inv_le_log_of_pos`), and `n/s → 1/2`, `n/(s-1) → 1/2` (`2n ∈ {s-1, s}`). `tendsto_of_tendsto_of_tendsto_of_le_of_le'`, then `Real.continuous_exp.tendsto`. -/
theorem rho_asymp :
    Tendsto (fun s : ℕ => (((s : ℝ) - 1) / s) ^ (s - (s + 1) / 2)) atTop (𝓝 (Real.exp (-1 / 2))) := by
  -- for s ≥ 2 the exponent n · log((s-1)/s) is squeezed between two sequences tending to -1/2
  have hbounds : ∀ s : ℕ, 2 ≤ s →
      -1 / 2 - 1 / (s : ℝ) ≤ ((s - (s + 1) / 2 : ℕ) : ℝ) * Real.log (((s : ℝ) - 1) / s) ∧
      ((s - (s + 1) / 2 : ℕ) : ℝ) * Real.log (((s : ℝ) - 1) / s) ≤ -1 / 2 + (1 / 2) * (1 / (s : ℝ)) := by
    intro s hs
    obtain ⟨n, hn⟩ : ∃ n, n = s - (s + 1) / 2 := ⟨_, rfl⟩
    rw [← hn]
    have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
    have hs0 : (s : ℝ) ≠ 0 := by positivity
    have hs1' : (s : ℝ) - 1 ≠ 0 := by linarith
    have hnat1 : s ≤ 2 * n + 1 := by omega
    have hnat2 : 2 * n ≤ s := by omega
    have hn1 : (s : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast hnat1
    have hn2 : 2 * (n : ℝ) ≤ s := by exact_mod_cast hnat2
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hx : 0 < ((s : ℝ) - 1) / s := div_pos (by linarith) (by positivity)
    have hup : Real.log (((s : ℝ) - 1) / s) ≤ -1 / (s : ℝ) := by
      have h := Real.log_le_sub_one_of_pos hx
      have e : ((s : ℝ) - 1) / s - 1 = -1 / (s : ℝ) := by
        rw [div_sub_one hs0]
        ring
      linarith
    have hlo : -1 / ((s : ℝ) - 1) ≤ Real.log (((s : ℝ) - 1) / s) := by
      have h := Real.one_sub_inv_le_log_of_pos hx
      have e : 1 - (((s : ℝ) - 1) / s)⁻¹ = -1 / ((s : ℝ) - 1) := by
        rw [inv_div, one_sub_div hs1']
        ring
      linarith
    have hs1 : (1 / (s : ℝ)) * s = 1 := by field_simp
    have hinv : 1 / (s : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hs2
    constructor
    · have h1 : (n : ℝ) * (-1 / ((s : ℝ) - 1)) ≤ (n : ℝ) * Real.log (((s : ℝ) - 1) / s) :=
        mul_le_mul_of_nonneg_left hlo hn0
      have h2 : -1 / 2 - 1 / (s : ℝ) ≤ (n : ℝ) * (-1 / ((s : ℝ) - 1)) := by
        have e : (n : ℝ) * (-1 / ((s : ℝ) - 1)) = (-(2 * (n : ℝ))) / (2 * ((s : ℝ) - 1)) := by
          field_simp
        rw [e, le_div_iff₀ (by linarith)]
        nlinarith [hs1, hinv, hn2]
      linarith
    · have h1 : (n : ℝ) * Real.log (((s : ℝ) - 1) / s) ≤ (n : ℝ) * (-1 / (s : ℝ)) :=
        mul_le_mul_of_nonneg_left hup hn0
      have h2 : (n : ℝ) * (-1 / (s : ℝ)) ≤ -1 / 2 + (1 / 2) * (1 / (s : ℝ)) := by
        have e : (n : ℝ) * (-1 / (s : ℝ)) = (-(2 * (n : ℝ))) / (2 * (s : ℝ)) := by
          field_simp
        rw [e, div_le_iff₀ (by linarith)]
        nlinarith [hs1, hn1]
      linarith
  have hinv : Tendsto (fun s : ℕ => 1 / (s : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hlo : Tendsto (fun s : ℕ => -1 / 2 - 1 / (s : ℝ)) atTop (𝓝 (-1 / 2 - 0)) :=
    tendsto_const_nhds.sub hinv
  have hhi : Tendsto (fun s : ℕ => -1 / 2 + (1 / 2) * (1 / (s : ℝ))) atTop
      (𝓝 (-1 / 2 + (1 / 2) * 0)) :=
    tendsto_const_nhds.add (hinv.const_mul _)
  have c1 : (-1 / 2 - 0 : ℝ) = -1 / 2 := by norm_num
  have c2 : (-1 / 2 + (1 / 2) * 0 : ℝ) = -1 / 2 := by norm_num
  rw [c1] at hlo
  rw [c2] at hhi
  have hE : Tendsto (fun s : ℕ => ((s - (s + 1) / 2 : ℕ) : ℝ) * Real.log (((s : ℝ) - 1) / s))
      atTop (𝓝 (-1 / 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with s hs using (hbounds s hs).1
    · filter_upwards [eventually_ge_atTop 2] with s hs using (hbounds s hs).2
  have hexp := (Real.continuous_exp.tendsto _).comp hE
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with s hs
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hx : 0 < ((s : ℝ) - 1) / s := div_pos (by linarith) (by positivity)
  simp only [Function.comp_apply]
  rw [Real.exp_nat_mul, Real.exp_log hx]

end Coalition
