import Mathlib

namespace SemiprimeFermat

open Finset

private theorem small_gcd_sum_le (G L : ℕ) :
    (∑ g ∈ Icc 1 G, (g * L).choose 2) ≤ G ^ 3 * L ^ 2 := by
  calc
    _ ≤ ∑ _g ∈ Icc 1 G, (G * L) ^ 2 := by
      apply sum_le_sum
      intro g hg
      exact (Nat.choose_le_pow _ _).trans
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (mem_Icc.mp hg).2) _)
    _ = _ := by simp [mul_pow]; ring

/-- Optimize the finite common-gcd estimate at the integral part of the fourth root. -/
theorem optimize_gcd_cut {E : ℝ} {X L : ℕ} (hX : 4 ≤ X)
    (finite_bound : ∀ G : ℕ, 0 < G → G ≤ X →
      E ≤ (Nat.sqrt X : ℝ) + ((∑ g ∈ Icc 1 G, (g * L).choose 2 : ℕ) : ℝ) +
        (X : ℝ) * (1 + Real.log X) / G) :
    E ≤ (X : ℝ) ^ (3 / 4 : ℝ) * (3 + (L : ℝ)^2 + 2 * Real.log X) := by
  let t := (X : ℝ) ^ (1 / 4 : ℝ)
  let G := ⌊t⌋₊
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have ht : 1 ≤ t := Real.one_le_rpow hx (by norm_num)
  have ht0 : 0 ≤ t := by linarith
  have ht4 : t ^ 4 = X := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have ht3 : t ^ 3 = (X : ℝ) ^ (3 / 4 : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hg : 0 < G := Nat.floor_pos.mpr ht
  have hg_le : (G : ℝ) ≤ t := Nat.floor_le ht0
  have hg_one : (1 : ℝ) ≤ G := by exact_mod_cast hg
  have h2g : t ≤ 2 * (G : ℝ) := by linarith [Nat.lt_floor_add_one t]
  have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht
  have ht3ge : 1 ≤ t ^ 3 := one_le_pow₀ ht
  have htx : t ≤ X := by nlinarith [mul_le_mul_of_nonneg_left ht3ge ht0]
  have hgX : G ≤ X := by exact_mod_cast hg_le.trans htx
  have hsqr : (Nat.sqrt X : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast Nat.sqrt_le' X
  have hsqrt_le : (Nat.sqrt X : ℝ) ≤ t ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hsqr, ht4]
  have hsqrt3 : (Nat.sqrt X : ℝ) ≤ t ^ 3 :=
    hsqrt_le.trans (by nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg t)])
  have hsum : ((∑ g ∈ Icc 1 G, (g * L).choose 2 : ℕ) : ℝ) ≤ t ^ 3 * (L : ℝ) ^ 2 := by
    have hc : ((∑ g ∈ Icc 1 G, (g * L).choose 2 : ℕ) : ℝ) ≤ (G : ℝ)^3 * (L : ℝ)^2 := by
      exact_mod_cast small_gcd_sum_le G L
    exact hc.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hg_le _) (by positivity))
  have hlog := Real.log_nonneg hx
  have hterm : (X : ℝ) * (1 + Real.log X) / G ≤ 2 * t ^ 3 * (1 + Real.log X) := by
    apply (div_le_iff₀ (by positivity : 0 < (G : ℝ))).mpr
    calc
      _ = t ^ 3 * (1 + Real.log X) * t := by rw [← ht4]; ring
      _ ≤ t ^ 3 * (1 + Real.log X) * (2 * G) := by gcongr
      _ = _ := by ring
  rw [← ht3]
  linarith only [finite_bound G hg hgX, hsum, hsqrt3, hterm]

/-- A single absolute constant works for all bases between 2 and the counting limit. -/
theorem optimize_uniform_log {X B : ℕ} (hX : 4 ≤ X) (hB : 2 ≤ B) (hBX : B ≤ X) :
    3 + (Nat.clog 2 B : ℝ)^2 + 2 * Real.log X ≤ 10 * (1 + (Real.log X)^2) := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hbpos : (0 : ℝ) < B := by linarith
  have hbx : (B : ℝ) ≤ X := by exact_mod_cast hBX
  have hlog := Real.log_nonneg hx
  have hlog2 : 1/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hb2 : 0 ≤ Real.logb 2 B := Real.logb_nonneg (by norm_num) hb
  have hceil := Nat.ceil_lt_add_one hb2
  have hclogEq : ⌈Real.logb 2 B⌉₊ = Nat.clog 2 B := by
    simpa only [Nat.cast_ofNat] using Real.natCeil_logb_natCast 2 B
  rw [hclogEq] at hceil
  have hquot : Real.logb 2 B ≤ 2 * Real.log X := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith [Real.log_le_log hbpos hbx, mul_nonneg hlog (le_of_lt hlog2 |> sub_nonneg.mpr)]
  have hclog : (Nat.clog 2 B : ℝ) ≤ 1 + 2 * Real.log X := by linarith
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (Nat.clog 2 B) : (0:ℝ) ≤ _) hclog 2
  nlinarith [sq_nonneg (Real.log X - 1)]

end SemiprimeFermat
