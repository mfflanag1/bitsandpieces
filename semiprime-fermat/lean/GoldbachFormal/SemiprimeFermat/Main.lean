import GoldbachFormal.SemiprimeFermat.Bound
import GoldbachFormal.SemiprimeFermat.Optimization

/-! # A uniform three-quarter exponent for semiprime Fermat pseudoprimes

The counting function includes prime squares. The quantitative theorems have
explicit constants and start at X = 4. The final two statements give the
fixed-base and moving-base asymptotics. -/

open Filter Asymptotics
namespace SemiprimeFermat

/-- Finite estimate at the optimized cutoff, retaining the dependence on the base. -/
theorem exceptional_card_fixed {B X : ℕ} (hB : 2 ≤ B) (hX : 4 ≤ X) :
    ((exceptional B X).card : ℝ) ≤
      (X : ℝ) ^ (3 / 4 : ℝ) * (3 + (Nat.clog 2 B : ℝ)^2 + 2 * Real.log X) :=
  optimize_gcd_cut hX (fun G hG _ => exceptional_card_le X B G hB hG)

/-- Uniform in the integer base from 2 through X, with absolute constant 10. -/
theorem exceptional_card_uniform {B X : ℕ} (hB : 2 ≤ B) (hX : 4 ≤ X) (hBX : B ≤ X) :
    ((exceptional B X).card : ℝ) ≤
      10 * ((X : ℝ) ^ (3 / 4 : ℝ) * (1 + (Real.log X)^2)) := by
  apply (exceptional_card_fixed hB hX).trans
  calc
    _ ≤ (X : ℝ) ^ (3 / 4 : ℝ) * (10 * (1 + (Real.log X)^2)) :=
      mul_le_mul_of_nonneg_left (optimize_uniform_log hX hB hBX) (by positivity)
    _ = _ := by ring

/-- For a single base, a single factor of log X suffices. -/
theorem exceptional_isBigO_fixed (B : ℕ) (hB : 2 ≤ B) :
    (fun X : ℕ => ((exceptional B X).card : ℝ)) =O[atTop]
      (fun X : ℕ => (X : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log X)) := by
  refine Asymptotics.IsBigO.of_bound (3 + (Nat.clog 2 B : ℝ)^2) ?_
  filter_upwards [eventually_ge_atTop 4] with X hX
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hl := Real.log_nonneg hx
  have hpow : 0 ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (exceptional B X).card),
    abs_of_nonneg (mul_nonneg hpow (by linarith : 0 ≤ 1 + Real.log X))]
  apply (exceptional_card_fixed hB hX).trans
  calc
    _ ≤ (X : ℝ) ^ (3 / 4 : ℝ) * ((3 + (Nat.clog 2 B : ℝ)^2) * (1 + Real.log X)) := by
      apply mul_le_mul_of_nonneg_left _ hpow
      nlinarith [mul_nonneg (sq_nonneg (Nat.clog 2 B : ℝ)) hl]
    _ = _ := by ring

/-- The same absolute big-O estimate holds along any admissible choice of bases. -/
theorem exceptional_isBigO_varying (B : ℕ → ℕ)
    (hb : ∀ᶠ X in atTop, 2 ≤ B X ∧ B X ≤ X) :
    (fun X : ℕ => ((exceptional (B X) X).card : ℝ)) =O[atTop]
      (fun X : ℕ => (X : ℝ) ^ (3 / 4 : ℝ) * (1 + (Real.log X)^2)) := by
  refine Asymptotics.IsBigO.of_bound 10 ?_
  filter_upwards [eventually_ge_atTop 4, hb] with X hX hB
  have hr : 0 ≤ (X : ℝ) ^ (3 / 4 : ℝ) * (1 + (Real.log X)^2) := by positivity
  simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (exceptional (B X) X).card), abs_of_nonneg hr]
    using exceptional_card_uniform hB.1 hX hB.2

end SemiprimeFermat
