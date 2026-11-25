import GoldbachFormal.Dyadic.Cancellation.FinalTypeII
import GoldbachFormal.Dyadic.Cancellation.Approximation

/-!
# Cancellation of prime exponential sums at irrational frequencies

The Selberg weighted exponential sum is `o(N log N)` uniformly over the frequencies
within `1/((Q+1) q)` of a reduced fraction whose denominator `q ≤ Q = ⌊N/(log N)⁸⌋`
exceeds a bound depending only on the tolerance. Dirichlet approximation then gives
`PrimeCancellation`: for every irrational `α` the mean of `e(α p)` over the primes
below `N` tends to zero.
-/

open Filter
open scoped Topology

namespace DyadicSign.PrimeRotation

theorem eventually_log_ge (c : ℝ) : ∀ᶠ N : ℕ in atTop, c ≤ Real.log (N:ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c

theorem eventually_sqrt_log_ge (c : ℝ) : ∀ᶠ N : ℕ in atTop, c ≤ √(Real.log (N:ℝ)) :=
  (Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop c

theorem eventually_log_log_cube_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Real.log (Real.log N) ^ 3 ≤ δ * Real.log N := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 3)).def hδ
  have h2 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually h
  filter_upwards [h2, eventually_log_ge 1] with N hN hL
  simp only [Function.comp_apply, id, Real.norm_eq_abs] at hN
  have h0 : 0 ≤ Real.log (N:ℝ) := by linarith
  rw [abs_of_nonneg h0] at hN
  exact (le_abs_self _).trans hN

theorem eventually_pow_log_le_exp_sqrt (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C * Real.log N ^ 72 ≤ Real.exp (√(Real.log N)) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 144
  have hη : (0:ℝ) < 1 / (|C| + 1) := by positivity
  have h1 := h.eventually (gt_mem_nhds hη)
  have h2 := (Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually h1
  filter_upwards [h2, eventually_log_ge 0] with N hN hL
  simp only [Function.comp_apply] at hN
  have hpow : √(Real.log (N:ℝ)) ^ 144 = Real.log N ^ 72 := by
    rw [show (144:ℕ) = 2 * 72 by norm_num, pow_mul, Real.sq_sqrt hL]
  rw [hpow, Real.exp_neg] at hN
  have hexp : 0 < Real.exp (√(Real.log (N:ℝ))) := Real.exp_pos _
  have hC : (0:ℝ) < |C| + 1 := by positivity
  have h3 : Real.log N ^ 72 * (|C| + 1) < Real.exp (√(Real.log (N:ℝ))) := by
    rw [← div_eq_mul_inv, div_lt_div_iff₀ hexp hC] at hN
    linarith
  have hp : (0:ℝ) ≤ Real.log N ^ 72 := by positivity
  have h4 : C * Real.log N ^ 72 ≤ |C| * Real.log N ^ 72 :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hp
  have h5 : |C| * Real.log N ^ 72 ≤ Real.log N ^ 72 * (|C| + 1) := by
    have : Real.log N ^ 72 * (|C| + 1) = |C| * Real.log N ^ 72 + Real.log N ^ 72 := by ring
    linarith
  linarith

theorem eventually_log_pow_le : ∀ᶠ N : ℕ in atTop, Real.log N ^ 18 ≤ (N:ℝ) := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 18)).def one_pos
  have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  filter_upwards [h2] with N hN
  simp only [id, Real.norm_eq_abs, one_mul] at hN
  rw [abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ (N:ℝ))] at hN
  exact (le_abs_self _).trans hN

theorem tendsto_cutoffQ : Tendsto cutoffQ atTop atTop := by
  have hreal : Tendsto (fun N : ℕ => (N:ℝ) / Real.log N ^ 8) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    have hB : (0:ℝ) < max b 1 := lt_max_of_lt_right one_pos
    have h := (Real.isLittleO_pow_log_id_atTop (n := 8)).def (inv_pos.mpr hB)
    have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
    filter_upwards [h2, eventually_log_ge 1] with N hN hL
    simp only [id, Real.norm_eq_abs] at hN
    have hpos : (0:ℝ) < Real.log N ^ 8 := pow_pos (by linarith) 8
    rw [abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ (N:ℝ)), abs_of_nonneg hpos.le] at hN
    rw [le_div_iff₀ hpos]
    have h3 := mul_le_mul_of_nonneg_left hN hB.le
    rw [← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul] at h3
    exact (mul_le_mul_of_nonneg_right (le_max_left b 1) hpos.le).trans h3
  exact tendsto_nat_floor_atTop.comp hreal

/-- The Selberg weighted sum is small uniformly near fractions with large
denominator. -/
theorem uniform_selberg_bound : ∀ ε : ℝ, 0 < ε → ∃ q₀ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (α : ℝ) (r : ℚ), q₀ ≤ r.den → r.den ≤ cutoffQ N →
      |α - r| ≤ 1 / (((cutoffQ N : ℝ) + 1) * r.den) →
      ‖selbergSum (fun m => phase (α * m)) N‖ ≤ ε * (N * Real.log N) := by
  intro ε hε
  set e := min ε 1 with he
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  set q₀ := ⌈max ((432 / e) ^ 2) ((645504 / e) ^ 4)⌉₊ with hq₀
  have hev : ∀ᶠ N : ℕ in atTop,
      (6 ≤ Real.log (N:ℝ) ∧ 96 / e ≤ Real.log (N:ℝ) ∧ 1152 / e ≤ Real.log (N:ℝ) ∧
        max 1 ((10 + 4 * (1032807 / e)) * (984 / e) ^ 2) ≤ Real.log (N:ℝ)) ∧
      192 / e ≤ √(Real.log (N:ℝ)) ∧
      Real.log (Real.log N) ^ 3 ≤ e / 4374 * Real.log N ∧
      2 * (2 * (1032807 / e) + 1) * (146 + 32 * (2 * (1032807 / e) + 1)) ^ 8 *
        Real.log N ^ 72 ≤ Real.exp (√(Real.log N)) ∧
      Real.log N ^ 18 ≤ (N:ℝ) := by
    filter_upwards [eventually_log_ge 6, eventually_log_ge (96 / e), eventually_log_ge (1152 / e),
      eventually_log_ge (max 1 ((10 + 4 * (1032807 / e)) * (984 / e) ^ 2)),
      eventually_sqrt_log_ge (192 / e), eventually_log_log_cube_le (by positivity : 0 < e / 4374),
      eventually_pow_log_le_exp_sqrt
        (2 * (2 * (1032807 / e) + 1) * (146 + 32 * (2 * (1032807 / e) + 1)) ^ 8),
      eventually_log_pow_le] with N h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨q₀, N₀, fun N hN α r hq hqQ hr => ?_⟩
  obtain ⟨⟨hL6, hL96, hL1152, hLmax⟩, hsqrt, hloglog, hexp, hN18⟩ := hN₀ N hN
  set L := Real.log (N:ℝ) with hL
  have hL1 : (1:ℝ) ≤ L := by linarith
  have hNpos : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN18
  have hqR : max ((432 / e) ^ 2) ((645504 / e) ^ 4) ≤ (r.den : ℝ) := by
    have h1 : (q₀ : ℝ) ≤ r.den := by exact_mod_cast hq
    exact (Nat.le_ceil _).trans h1
  have hq1 : (432 / e) ^ 2 ≤ (r.den : ℝ) := (le_max_left _ _).trans hqR
  have hq2 : (645504 / e) ^ 4 ≤ (r.den : ℝ) := (le_max_right _ _).trans hqR
  have h96 : 96 ≤ e * L ^ 6 := by
    have h1 : L ≤ L ^ 6 := le_self_pow₀ hL1 (by norm_num)
    have h2 : 96 ≤ e * L := by
      have := (div_le_iff₀ he0).mp hL96
      linarith
    have h3 : e * L ≤ e * L ^ 6 := mul_le_mul_of_nonneg_left h1 he0.le
    linarith
  have h2N : 2 * L ^ 8 ≤ N := by
    have h10 : (2:ℝ) ≤ L ^ 10 := le_trans (by linarith) (le_self_pow₀ hL1 (by norm_num))
    have e18 : L ^ 18 = L ^ 10 * L ^ 8 := by ring
    have : 2 * L ^ 8 ≤ L ^ 10 * L ^ 8 := mul_le_mul_of_nonneg_right h10 (by positivity)
    linarith
  have hL2 : (10 + 4 * (1032807 / e)) * (984 / e) ^ 2 ≤ L ^ 2 := by
    have h1 : L ≤ L ^ 2 := le_self_pow₀ hL1 (by norm_num)
    exact ((le_max_right _ _).trans hLmax).trans h1
  have hI := typeI_final he0 hL6 h96 hloglog h2N hq1 hqQ hr
  have hII := typeII_final he0 he1 hL6 hsqrt hL1152 hexp hN18 hL2 hq2 hqQ hr
  have hNL : 0 ≤ (N:ℝ) * L := by positivity
  rw [selbergSum_eq]
  calc ‖typeISum (fun m => phase (α * m)) N - typeIISum (fun m => phase (α * m)) N‖
      ≤ ‖typeISum (fun m => phase (α * m)) N‖ + ‖typeIISum (fun m => phase (α * m)) N‖ :=
        norm_sub_le _ _
    _ ≤ e / 2 * (N * L) + e / 2 * (N * L) := add_le_add hI hII
    _ = e * (N * L) := by ring
    _ ≤ ε * (N * L) := mul_le_mul_of_nonneg_right heε hNL

/-- Cancellation of the Selberg weighted exponential sums at every irrational
frequency. -/
theorem selbergCancellation : SelbergCancellation :=
  selbergCancellation_of_uniform cutoffQ tendsto_cutoffQ uniform_selberg_bound

/-- Vinogradov's theorem in the qualitative form used by the prime rotation
argument: for every irrational `α`, the mean of `e(α p)` over the primes below `N`
tends to zero. -/
theorem primeCancellation : PrimeCancellation :=
  primeCancellation_of_selberg selbergCancellation

end DyadicSign.PrimeRotation
