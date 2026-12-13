import Mathlib.Tactic

namespace WeightedMycielski
noncomputable section

def mass (u r : ℝ) : ℝ := 4 + 2*u + r

def cutA (u r : ℝ) : ℝ := 9/25 + 3*u/2 + r + u*r/2

def cutB (u r : ℝ) : ℝ := 3/4 + u * min r 1

def slackA (u r : ℝ) : ℝ := mass u r ^ 2 - 25 * cutA u r

def slackB (u r : ℝ) : ℝ := mass u r ^ 2 - 25 * cutB u r

theorem slackA_expand (u r : ℝ) :
    slackA u r = 7-(43/2+17*r/2)*u-17*r+4*u^2+r^2 := by
  unfold slackA mass cutA
  ring

theorem slackB_expand (u r : ℝ) (hr : r ≤ 1) :
    slackB u r = 4*u^2 + (16-21*r)*u + 8*r + r^2 - 11/4 := by
  unfold slackB mass cutB
  rw [min_eq_left hr]
  ring

theorem aux_r_poly (r : ℝ) :
    (9:ℝ) ≤ 425*r^2 - 2163*r/8 + 423/8 := by
  nlinarith [sq_nonneg (r - 2163/6800)]

theorem one_slack_ge (u r : ℝ) (hu : 0 ≤ u) (hr : 0 ≤ r) :
    (1/10 : ℝ) ≤ slackA u r ∨ (1/10 : ℝ) ≤ slackB u r := by
  by_cases Hr : 1 ≤ r
  · right
    unfold slackB mass cutB
    rw [min_eq_right Hr]
    have hh : 0 ≤ (r-1)*(9+4*u+r) := mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg (2*u-5/4)]
  have hr1 : r ≤ 1 := le_of_lt (lt_of_not_ge Hr)
  by_cases Hmid : 11/32 ≤ r
  · right
    rw [slackB_expand u r hr1]
    by_cases Hupper : r ≤ 16/21
    · have hm : 0 ≤ (16-21*r)*u := mul_nonneg (by linarith) hu
      have hx : 0 ≤ (r-11/32)*(r+11/32) := mul_nonneg (by linarith) (by linarith)
      nlinarith [sq_nonneg u]
    · have hm : 0 ≤ (21-21*r)*u := mul_nonneg (by linarith) hu
      nlinarith [sq_nonneg (2*u-5/4),sq_nonneg r]
  by_cases hb : (1/10 : ℝ) ≤ slackB u r
  · exact Or.inr hb
  left
  have hpos : 0 < 16-21*r := by linarith
  have hK : 0 ≤ 43/2+17*r/2 := by linarith
  have hu' : u * (16-21*r) ≤ 57/20-8*r := by
    rw [slackB_expand u r hr1] at hb
    nlinarith [sq_nonneg u,sq_nonneg r]
  have hb' := mul_le_mul_of_nonneg_left hu' hK
  have hm : 0 ≤ (4*u^2+r^2)*(16-21*r) := mul_nonneg (by positivity) hpos.le
  have hcmp :
      425*r^2 - 2163*r/8 + 423/8 - (43/2+17*r/2)/10 ≤
          slackA u r * (16-21*r) := by
    rw [slackA_expand]
    nlinarith
  apply (le_of_mul_le_mul_right ?_ hpos)
  have hpoly := aux_r_poly r
  linarith

theorem normalized_double_lift_bound (u r : ℝ) (hu : 0 ≤ u) (hr : 0 ≤ r) :
    min (cutA u r) (cutB u r) ≤ (999/25000:ℝ) * mass u r ^ 2 := by
  by_cases H : mass u r ≤ 10
  · have hn : 0 ≤ mass u r := by unfold mass; linarith
    have hs : mass u r ^ 2 ≤ 100 := by
      nlinarith [mul_nonneg (show 0 ≤ 10-mass u r by linarith) (show 0 ≤ 10+mass u r by linarith)]
    rcases one_slack_ge u r hu hr with ha | hb
    · apply (min_le_left _ _).trans
      unfold slackA at ha
      linarith
    · apply (min_le_right _ _).trans
      unfold slackB at hb
      linarith
  · have hn : 10 ≤ mass u r := by linarith
    have hb : cutB u r ≤ mass u r / 2 - 5/4 := by
      unfold cutB mass
      have hx := mul_le_mul_of_nonneg_left (min_le_right r (1:ℝ)) hu
      linarith
    have hpoly : 0 ≤ (mass u r-10)*(3*mass u r/80-1/8) :=
      mul_nonneg (by linarith) (by linarith)
    have hn2 : 0 ≤ mass u r ^ 2 := sq_nonneg _
    exact (min_le_right _ _).trans (hb.trans (by nlinarith))

theorem perturbation_coefficient :
    (999/25000:ℝ) * (1+1/10000)^2 ≤ (1/25:ℝ) * (1-1/10000)^2 := by
  norm_num

theorem robust_slack (N N' bad bad' : ℝ) (hN : 0 ≤ N)
    (hN' : N * (1-1/10000) ≤ N')
    (hbad : bad ≤ (999/25000:ℝ) * N^2)
    (hbad' : bad' ≤ bad * (1+1/10000)^2) :
    bad' ≤ N'^2 / 25 := by
  have hNN : (N * (1-1/10000))^2 ≤ N'^2 := by
    apply pow_le_pow_left₀
    · positivity
    · exact hN'
  have hbad'' := mul_le_mul_of_nonneg_right hbad (show (0:ℝ) ≤ (1+1/10000)^2 by positivity)
  have hcoef := mul_le_mul_of_nonneg_right perturbation_coefficient (sq_nonneg N)
  nlinarith

#print axioms normalized_double_lift_bound
#print axioms robust_slack
end
end WeightedMycielski

