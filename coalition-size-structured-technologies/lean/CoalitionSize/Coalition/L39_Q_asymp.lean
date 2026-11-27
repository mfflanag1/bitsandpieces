import CoalitionSize.Coalition.DefsLadder
import CoalitionSize.Coalition.L38_Q_sq_wallis

/-!
# Coalition skeleton lemma L39: `Q_asymp`

Group: asym. Difficulty guess: hard. Uses: Q_sq_wallis.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L39_Q_asymp.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

private lemma Q_real_nonneg (k : ℕ) : 0 ≤ (Q k : ℝ) := by
  unfold Q
  push_cast
  apply Finset.prod_nonneg
  intro m hm
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  apply div_nonneg <;> linarith

/-- `Q_k / √k → √π / 2`.

**Proof hint.** For `k ≥ 1`, `Q_k/√k = √(W_k · (2k+1)/(4k))` (`Q_k ≥ 0`, `Real.sqrt_sq`, `Real.sqrt_div`, `Q_sq_wallis`). `Real.Wallis.tendsto_W_nhds_pi_div_two` and `(2k+1)/(4k) → 1/2` (`tendsto_natCast_div_add_atTop`-style lemmas or `Filter.Tendsto.div_atTop`); product limit `π/4`, `Real.continuous_sqrt.tendsto`, `√(π/4) = √π/2`. Use `Filter.Tendsto.congr'` with `Filter.eventually_atTop` (`k ≥ 1`). -/
theorem Q_asymp : Tendsto (fun k : ℕ => (Q k : ℝ) / Real.sqrt k) atTop (𝓝 (Real.sqrt Real.pi / 2)) := by
  -- the ratio W_k (2k+1)/(4k) tends to π/4
  have hW : Tendsto (fun k : ℕ => Real.Wallis.W k) atTop (𝓝 (Real.pi / 2)) :=
    Real.Wallis.tendsto_W_nhds_pi_div_two
  have hinv : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun k : ℕ => (2 + 1 / (k : ℝ)) / 4) atTop (𝓝 ((2 + 0) / 4)) :=
    ((tendsto_const_nhds.add hinv).div_const 4)
  have hprod : Tendsto (fun k : ℕ => Real.Wallis.W k * ((2 + 1 / (k : ℝ)) / 4)) atTop
      (𝓝 (Real.pi / 2 * ((2 + 0) / 4))) := hW.mul h2
  have hsq : Tendsto (fun k : ℕ => Real.sqrt (Real.Wallis.W k * ((2 + 1 / (k : ℝ)) / 4)))
      atTop (𝓝 (Real.sqrt (Real.pi / 2 * ((2 + 0) / 4)))) :=
    (Real.continuous_sqrt.tendsto _).comp hprod
  have hc : Real.sqrt (Real.pi / 2 * ((2 + 0) / 4)) = Real.sqrt Real.pi / 2 := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [show Real.pi / 2 * ((2 + 0) / 4) = Real.pi / 4 by ring]
    rw [show (4 : ℝ) = 4 from rfl, Real.sqrt_div Real.pi_pos.le, h4]
  rw [hc] at hsq
  refine hsq.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun k hk => ?_⟩
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hkpos : (0 : ℝ) < k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have e1 : Real.Wallis.W k * ((2 + 1 / (k : ℝ)) / 4) = (Q k : ℝ) ^ 2 / k := by
    rw [Q_sq_wallis k hk]
    field_simp
  rw [e1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Q_real_nonneg k)]

end Coalition
