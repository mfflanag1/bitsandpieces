import Mathlib

open Finset Filter Complex
open scoped Topology
namespace DyadicSign.PrimeRotation

noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase, phase, phase, ← Complex.exp_add]
  push_cast
  ring_nf

theorem phase_nat_mul (k : ℕ) (x : ℝ) : phase (k*x) = phase x ^ k := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

private theorem phase_quarter : phase (1/4) = I := by
  unfold phase
  convert Complex.exp_pi_div_two_mul_I using 2 <;> push_cast <;> ring

private theorem phase_shift (α : ℝ) (k p : ℕ) :
    phase ((α+k/4)*p) = phase (α*p) * (I ^ (p%4)) ^ k := by
  rw [show (α+k/4)*p = α*p + k*(p*(1/4)) by ring, phase_add, phase_nat_mul,
    phase_nat_mul, phase_quarter, Complex.I_pow_eq_pow_mod p]

/-- Exact finite Fourier projection onto the class 1 modulo 4. -/
theorem quarter_projector (α : ℝ) (p : ℕ) :
    (if p%4=1 then phase (α*p) else 0) =
      (phase (α*p) - I * phase ((α+1/4)*p) - phase ((α+2/4)*p) +
        I * phase ((α+3/4)*p)) / 4 := by
  have aux (k : ℕ) := phase_shift α k p
  simpa only [Nat.cast_ofNat, Nat.cast_one] using (show
    (if p%4=1 then phase (α*p) else 0) =
      (phase (α*p) - I * phase ((α+(1:ℕ)/4)*p) - phase ((α+(2:ℕ)/4)*p) +
        I * phase ((α+(3:ℕ)/4)*p)) / 4 by
    rw [aux 1, aux 2, aux 3]
    have h := Nat.mod_lt p (by decide : 0<4)
    interval_cases hr : p%4 <;> simp [hr, pow_succ, mul_assoc, ← mul_assoc I I] <;>
      ring_nf <;> simp [I_sq] <;> ring)

noncomputable def primeMean (N : ℕ) (f : ℕ → ℂ) : ℂ :=
  (∑ p ∈ N.primesBelow, f p) / N.primesBelow.card

/-- Vinogradov's unweighted exponential-sum statement over all primes. -/
def PrimeCancellation : Prop := ∀ α : ℝ, Irrational α →
  Tendsto (fun N => primeMean N (fun p => phase (α*p))) atTop (𝓝 0)

theorem one_mod_four_cancellation (vin : PrimeCancellation) {α : ℝ} (hα : Irrational α) :
    Tendsto (fun N => primeMean N (fun p => if p%4=1 then phase (α*p) else 0))
      atTop (𝓝 0) := by
  have h (k : ℕ) := vin (α + ((k:ℚ)/4 : ℚ)) (hα.add_ratCast _)
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  push_cast at h₁ h₂ h₃
  have lim := ((((vin α hα).sub (h₁.const_mul I)).sub h₂).add (h₃.const_mul I)).div_const 4
  convert lim.congr (fun N => ?_) using 1
  · norm_num
  simp only [primeMean, quarter_projector, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end DyadicSign.PrimeRotation

