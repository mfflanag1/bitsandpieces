import CoalitionSize.Coalition.DefsLadder
import CoalitionSize.Coalition.L39_Q_asymp
import CoalitionSize.Coalition.L40_rho_asymp
import CoalitionSize.Coalition.L41_B_decomp

/-!
# Coalition skeleton lemma L42: `B_asymp`

Group: asym. Difficulty guess: hard. Uses: Q_asymp, rho_asymp, B_decomp.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L42_B_asymp.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- `B_s / √s → √(2π)/(3√e)` (note.tex l. 207–208).

**Proof hint.** `Filter.Tendsto.congr'` with `B_decomp` (eventually `s ≥ 1`). Limits of the factors: `1/√s → 0`; `(s-1)/s → 1`; `s/((s+1)/2) → 2` (`(s+1)/2 ∈ [s/2, (s+1)/2]`, squeeze) so the square root `→ √2`; `Q_asymp.comp` with `(s+1)/2 → ∞` (`Filter.tendsto_atTop_mono`); `rho_asymp`. Combine with `Tendsto.add`, `Tendsto.mul`. Constant: `(2/3)·√2·(√π/2)·e^{-1/2} = √(2π)/(3√e)` using `Real.sqrt_mul`, `Real.exp_half` (`exp (x/2) = √(exp x)`), `Real.exp_neg`. -/
theorem B_asymp : Tendsto (fun s : ℕ => (B s : ℝ) / Real.sqrt s) atTop
    (𝓝 (Real.sqrt (2 * Real.pi) / (3 * Real.sqrt (Real.exp 1)))) := by
  have hinv : Tendsto (fun s : ℕ => 1 / (s : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  -- 1/√s → 0
  have hA : Tendsto (fun s : ℕ => 1 / Real.sqrt (s : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  -- (s-1)/s → 1
  have hR : Tendsto (fun s : ℕ => ((s : ℝ) - 1) / s) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hinv
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  -- h(s) = (s+1)/2 → ∞
  have hhalf : Tendsto (fun s : ℕ => (s + 1) / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨2 * b, fun a ha => by omega⟩
  -- s/h → 2 and so √(s/h) → √2
  have hratio : Tendsto (fun s : ℕ => (s : ℝ) / (((s + 1) / 2 : ℕ) : ℝ)) atTop (𝓝 2) := by
    have hlow : Tendsto (fun s : ℕ => 2 - 2 * (1 / (s : ℝ))) atTop (𝓝 (2 - 2 * 0)) :=
      tendsto_const_nhds.sub (hinv.const_mul 2)
    rw [mul_zero, sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with s hs
      have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
      have hnat1 : s ≤ 2 * ((s + 1) / 2) := by omega
      have hnat2 : 2 * ((s + 1) / 2) ≤ s + 1 := by omega
      have hh1 : (s : ℝ) ≤ 2 * (((s + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat1
      have hh2 : 2 * (((s + 1) / 2 : ℕ) : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast hnat2
      have hpos : (0 : ℝ) < (((s + 1) / 2 : ℕ) : ℝ) := by
        have : 1 ≤ (s + 1) / 2 := by omega
        exact_mod_cast (by omega : 0 < (s + 1) / 2)
      have hs0 : (0 : ℝ) < s := by linarith
      rw [le_div_iff₀ hpos]
      have e : (2 - 2 * (1 / (s : ℝ))) * (((s + 1) / 2 : ℕ) : ℝ) ≤ (s : ℝ) := by
        have h3 : (1 / (s : ℝ)) * s = 1 := by field_simp
        have h4 : (1 / (s : ℝ)) * (((s + 1) / 2 : ℕ) : ℝ) * 2 ≥ 0 := by positivity
        nlinarith [h3, hh2, hs1, h4]
      exact e
    · filter_upwards [eventually_ge_atTop 1] with s hs
      have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
      have hnat1 : s ≤ 2 * ((s + 1) / 2) := by omega
      have hh1 : (s : ℝ) ≤ 2 * (((s + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat1
      have hpos : (0 : ℝ) < (((s + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < (s + 1) / 2)
      rw [div_le_iff₀ hpos]
      linarith
  have hsq : Tendsto (fun s : ℕ => Real.sqrt ((s : ℝ) / (((s + 1) / 2 : ℕ) : ℝ))) atTop
      (𝓝 (Real.sqrt 2)) :=
    (Real.continuous_sqrt.tendsto _).comp hratio
  have hQ : Tendsto (fun s : ℕ => (Q ((s + 1) / 2) : ℝ) / Real.sqrt (((s + 1) / 2 : ℕ) : ℝ))
      atTop (𝓝 (Real.sqrt Real.pi / 2)) :=
    Q_asymp.comp hhalf
  have hρ := rho_asymp
  have hmain := hA.add ((((hR.const_mul (2 / 3)).mul hsq).mul hQ).mul hρ)
  have hval : (0 + 2 / 3 * 1 * Real.sqrt 2 * (Real.sqrt Real.pi / 2) * Real.exp (-1 / 2)) =
      Real.sqrt (2 * Real.pi) / (3 * Real.sqrt (Real.exp 1)) := by
    have hE : Real.exp (-1 / 2) = 1 / Real.sqrt (Real.exp 1) := by
      rw [← Real.exp_half, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.exp_neg, one_div, inv_eq_one_div]
    have hse : Real.sqrt (Real.exp 1) ≠ 0 := (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne'
    rw [hE, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi]
    field_simp
    ring
  rw [hval] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  exact (B_decomp s hs).symm

end Coalition
