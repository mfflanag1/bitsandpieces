import GoldbachFormal.Dyadic.PrimeKernel

/-!
# Exponential sums with monotone weights

A quantitative lower bound for `‖phase θ - 1‖` in terms of the distance from `θ`
to the nearest integer, and the partial-summation bound for
`∑_{m ≤ M} w(m) phase(θ m)` with a nonnegative monotone weight.
-/

open Finset
open scoped Topology

namespace DyadicSign.PrimeRotation

theorem phase_intCast (k : ℤ) : phase k = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast
  ring

theorem phase_sub_round (θ : ℝ) : phase (θ - round θ) = phase θ := by
  have h := phase_add (θ - round θ) (round θ)
  rw [sub_add_cancel, phase_intCast, mul_one] at h
  exact h.symm

/-- The chord from `1` to `phase θ` is at least four times the distance from `θ`
to the nearest integer. -/
theorem four_mul_abs_sub_round_le (θ : ℝ) : 4 * |θ - round θ| ≤ ‖phase θ - 1‖ := by
  set t := θ - round θ with ht
  have hle : |t| ≤ 1 / 2 := abs_sub_round θ
  have hnorm : ‖phase t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
    have h := Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * t)
    rw [show Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
      ring] at h
    rw [phase, h, norm_mul, Real.norm_ofNat, Real.norm_eq_abs,
      show 2 * Real.pi * t / 2 = Real.pi * t by ring]
  rw [← phase_sub_round, hnorm]
  have hsin : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
    have h0 : 0 ≤ Real.pi * |t| := mul_nonneg Real.pi_pos.le (abs_nonneg t)
    have h1 : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have h2 := Real.mul_le_sin h0 h1
    have h3 : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by
      field_simp
    have h4 : Real.sin (Real.pi * |t|) = |Real.sin (Real.pi * t)| := by
      rcases abs_cases t with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [h, abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos])
      · rw [h, mul_neg, Real.sin_neg, abs_of_nonpos]
        have : 0 ≤ Real.sin (Real.pi * -t) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
            (by nlinarith [Real.pi_pos])
        rw [mul_neg, Real.sin_neg] at this
        linarith
    linarith
  linarith

private theorem norm_geom_sum_le {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (k : ℕ) :
    ‖∑ j ∈ range k, z ^ j‖ ≤ 2 / ‖z - 1‖ := by
  rw [geom_sum_eq hz1, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖z ^ k - 1‖ ≤ ‖z ^ k‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num

/-- Partial summation against a nonnegative monotone weight. -/
theorem norm_sum_range_mul_pow_le {w : ℕ → ℝ} (hw0 : ∀ m, 0 ≤ w m) (hmono : Monotone w)
    {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (M : ℕ) :
    ‖∑ m ∈ range (M + 1), (w m : ℂ) * z ^ m‖ ≤ 4 * w M / ‖z - 1‖ := by
  have hB : 0 ≤ 2 / ‖z - 1‖ := by positivity
  have h := sum_range_by_parts (fun m => (w m : ℂ)) (fun m => z ^ m) (M + 1)
  simp only [smul_eq_mul, Nat.add_sub_cancel] at h
  rw [h]
  have h1 : ‖(w M : ℂ) * ∑ i ∈ range (M + 1), z ^ i‖ ≤ w M * (2 / ‖z - 1‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 M)]
    exact mul_le_mul_of_nonneg_left (norm_geom_sum_le hz hz1 _) (hw0 M)
  have h2 : ‖∑ i ∈ range M, ((w (i + 1) : ℂ) - (w i : ℂ)) * ∑ j ∈ range (i + 1), z ^ j‖ ≤
      (w M - w 0) * (2 / ‖z - 1‖) := by
    calc _ ≤ ∑ i ∈ range M, (w (i + 1) - w i) * (2 / ‖z - 1‖) := by
          refine norm_sum_le_of_le _ fun i _ => ?_
          have hd : 0 ≤ w (i + 1) - w i := sub_nonneg.mpr (hmono (Nat.le_succ i))
          rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hd]
          exact mul_le_mul_of_nonneg_left (norm_geom_sum_le hz hz1 _) hd
      _ = (w M - w 0) * (2 / ‖z - 1‖) := by
          rw [← sum_mul, sum_range_sub]
  calc _ ≤ w M * (2 / ‖z - 1‖) + (w M - w 0) * (2 / ‖z - 1‖) := (norm_sub_le _ _).trans
        (add_le_add h1 h2)
    _ ≤ 4 * w M / ‖z - 1‖ := by
        have : (w M - w 0) * (2 / ‖z - 1‖) ≤ w M * (2 / ‖z - 1‖) :=
          mul_le_mul_of_nonneg_right (by linarith [hw0 0]) hB
        calc _ ≤ w M * (2 / ‖z - 1‖) + w M * (2 / ‖z - 1‖) := by linarith
          _ = 4 * w M / ‖z - 1‖ := by ring

theorem monotone_log_sq : Monotone (fun m : ℕ => Real.log m ^ 2) := by
  intro a b hab
  show Real.log (a : ℝ) ^ 2 ≤ Real.log (b : ℝ) ^ 2
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have h0 : Real.log ((0 : ℕ) : ℝ) ^ 2 = 0 := by simp
    rw [h0]
    positivity
  · have h1 : 0 ≤ Real.log (a : ℝ) := Real.log_natCast_nonneg a
    have h2 : Real.log (a : ℝ) ≤ Real.log b :=
      Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)
    exact pow_le_pow_left₀ h1 h2 2

/-- The `log²` weighted exponential sum at a frequency `θ` that is not an integer. -/
theorem norm_sum_log_sq_phase_le (θ : ℝ) (hθ : θ - round θ ≠ 0) (M : ℕ) :
    ‖∑ m ∈ Ioc 0 M, ((Real.log m ^ 2 : ℝ) : ℂ) * phase (θ * m)‖ ≤
      Real.log M ^ 2 / |θ - round θ| := by
  have hpos : 0 < |θ - round θ| := abs_pos.mpr hθ
  have hgap := four_mul_abs_sub_round_le θ
  have hz1 : phase θ ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hgap
    linarith
  have hsum : ∑ m ∈ Ioc 0 M, ((Real.log m ^ 2 : ℝ) : ℂ) * phase (θ * m) =
      ∑ m ∈ range (M + 1), ((Real.log m ^ 2 : ℝ) : ℂ) * phase θ ^ m := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M)]
    simp only [Nat.cast_zero, Real.log_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Complex.ofReal_zero, zero_mul, zero_add]
    refine sum_congr ?_ fun m _ => ?_
    · ext m; simp; omega
    · rw [mul_comm θ, phase_nat_mul]
  rw [hsum]
  refine (norm_sum_range_mul_pow_le (fun m => sq_nonneg _) monotone_log_sq (norm_phase θ) hz1
    M).trans ?_
  have hw : 0 ≤ Real.log (M : ℝ) ^ 2 := sq_nonneg _
  rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hgap) hpos]
  nlinarith

end DyadicSign.PrimeRotation
