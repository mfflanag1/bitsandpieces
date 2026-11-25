import GoldbachFormal.Dyadic.PrimeFourier

open Finset Filter Complex
open scoped Topology ComplexConjugate
namespace DyadicSign.PrimeRotation

theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by simp [phase, Complex.norm_exp]
private theorem phase_int (k : ℤ) : phase k = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast
  ring
private theorem phase_eq_one {x : ℝ} (hx : phase x = 1) : ∃ k : ℤ, x = k := by
  obtain ⟨k,h⟩ := Complex.exp_eq_one_iff.mp hx
  refine ⟨k, ?_⟩
  apply_fun Complex.im at h
  simp at h
  nlinarith [Real.pi_pos]
private theorem phase_fract (x : ℝ) : phase (Int.fract x) = phase x := by
  rw [Int.fract, sub_eq_add_neg, phase_add, ← Int.cast_neg, phase_int, mul_one]

/-- A phase bounded away from integers is uniformly separated from 1 on the circle. -/
theorem phase_gap {δ : ℝ} (hδ : 0 < δ) : ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ,
    (¬ ∃ j : ℤ, |x+j| < δ) → d ≤ ‖phase x - 1‖ := by
  let w := min δ (1/4)
  have hw : 0 < w := lt_min hδ (by norm_num)
  have hle : w ≤ (1/4 : ℝ) := min_le_right .. 
  have hc : Continuous (fun x : ℝ => ‖phase x - 1‖) := by unfold phase; fun_prop
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr
    (show w ≤ 1-w by linarith)) hc.continuousOn
  refine ⟨‖phase t - 1‖,norm_pos_iff.mpr (sub_ne_zero.mpr ?_),fun x hx => ?_⟩
  · intro he
    obtain ⟨k,hk⟩ := phase_eq_one he
    have hh : (0 : ℝ) < k ∧ (k:ℝ) < 1 := by rcases ht with ⟨ht,ht'⟩; constructor <;> linarith
    have hz : (0 : ℤ) < k ∧ k < 1 := by exact_mod_cast hh
    omega
  · rw [← phase_fract x]
    apply isMinOn_iff.mp hmin
    have h₀ := Int.fract_nonneg x
    have h₁ := Int.fract_lt_one x
    have h := min_le_left δ (1/4 : ℝ)
    constructor
    · by_contra! hn
      apply hx
      refine ⟨-⌊x⌋, ?_⟩
      simpa [Int.fract, sub_eq_add_neg] using ((abs_of_nonneg h₀).trans_lt (hn.trans_le h))
    · by_contra! hn
      apply hx
      refine ⟨-⌊x⌋-1, ?_⟩
      rw [Int.cast_sub, Int.cast_neg, Int.cast_one, abs_lt]
      change x - (⌊x⌋:ℝ) < 1 at h₁
      change 1-w < x - (⌊x⌋:ℝ) at hn
      constructor <;> linarith

/-- Squared modulus of an unnormalised geometric sum. -/
noncomputable def energy (K : ℕ) (x : ℝ) : ℝ := ‖∑ k ∈ range K, phase x ^ k‖ ^ 2

theorem energy_le (K : ℕ) (x : ℝ) : energy K x ≤ (K:ℝ)^2 := by
  have h := norm_sum_le (range K) (fun k => phase x ^ k)
  simp [norm_pow, norm_phase] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h _

theorem energy_le_of_gap (K : ℕ) {x d : ℝ} (hd : 0<d) (hx : d ≤ ‖phase x - 1‖) :
    energy K x ≤ (2/d)^2 := by
  have hb : ‖phase x ^ K - 1‖ ≤ 2 := by
    simpa [norm_pow, norm_phase, one_add_one_eq_two] using norm_sub_le (phase x ^ K) (1:ℂ)
  rw [← geom_sum_mul (phase x) K, norm_mul] at hb
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (le_div_iff₀ hd).mpr
  exact (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans hb

private theorem phase_sub (u v : ℝ) : phase (u-v) = phase u * conj (phase v) := by
  rw [sub_eq_add_neg, phase_add]
  congr 1
  unfold phase
  rw [← Complex.exp_conj]
  simp [show (2:ℂ) = 1+1 by norm_num, map_add, map_one]

theorem energy_expansion (K : ℕ) (x : ℝ) : (energy K x : ℂ) =
    ∑ j ∈ range K, ∑ k ∈ range K, phase (((j:ℝ)-k)*x) := by
  rw [energy, Complex.ofReal_pow, ← Complex.mul_conj']
  simp_rw [map_sum, sum_mul, mul_sum, map_pow, sub_mul, phase_sub, phase_nat_mul, map_pow]

end DyadicSign.PrimeRotation

