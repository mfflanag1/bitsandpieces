import GoldbachFormal.Dyadic.PrimeClassMass
import GoldbachFormal.Dyadic.PrimeKernel

/-!
# From weighted prime sums to the unweighted prime mean

For a bounded sequence `f`, cancellation of the von Mangoldt weighted sum
`∑_{m ≤ n} Λ(m) f(m) = o(n)`, or of the Selberg weighted sum
`∑_{m ≤ n} Λ(m) log(m) f(m) = o(n log n)`, implies that the mean of `f` over the
primes below `N` tends to zero. The comparison errors are real: prime powers are
controlled by `ψ - θ = o(x)` and the replacement of `log p` by `log x` by
`π(x) log x - θ(x) = o(x)`.
-/

open Finset Filter Real Asymptotics Chebyshev
open ArithmeticFunction hiding log id
open scoped Topology

namespace DyadicSign.PrimeRotation

/-- Sum of `f` over the primes `p ≤ n`. -/
noncomputable def primeSum (f : ℕ → ℂ) (n : ℕ) : ℂ := ∑ p ∈ Ioc 0 n with p.Prime, f p

/-- The von Mangoldt weighted sum `∑_{m ≤ n} Λ(m) f(m)`. -/
noncomputable def mangoldtSum (f : ℕ → ℂ) (n : ℕ) : ℂ := ∑ m ∈ Ioc 0 n, (Λ m : ℂ) * f m

/-- The Selberg weighted sum `∑_{m ≤ n} Λ(m) log(m) f(m)`. -/
noncomputable def selbergSum (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ Ioc 0 n, ((Λ m * log m : ℝ) : ℂ) * f m

private theorem psi_natCast (n : ℕ) : ψ n = ∑ m ∈ Ioc 0 n, Λ m := by
  simp [Chebyshev.psi]

private theorem theta_natCast (n : ℕ) : θ n = ∑ p ∈ Ioc 0 n with p.Prime, log p := by
  simp [Chebyshev.theta]

private theorem card_primes_Ioc (n : ℕ) : (#{p ∈ Ioc 0 n | p.Prime} : ℝ) = n.primeCounting := by
  rw [← Nat.primesLE_eq_filter_Ioc_zero, Nat.primesLE_card_eq_primeCounting]

private theorem psi_sub_theta_natCast (n : ℕ) :
    ψ n - θ n = ∑ m ∈ Ioc 0 n with ¬ m.Prime, Λ m := by
  simpa using psi_sub_theta_eq_sum_not_prime (n : ℝ)

/-- Replacing `log p` by `log n` and dropping prime powers costs at most the two
real Chebyshev errors. -/
theorem norm_log_mul_primeSum_sub_mangoldtSum_le {f : ℕ → ℂ} (hf : ∀ m, ‖f m‖ ≤ 1) (n : ℕ) :
    ‖(log n : ℂ) * primeSum f n - mangoldtSum f n‖ ≤
      ((n.primeCounting : ℝ) * log n - θ n) + (ψ n - θ n) := by
  have hsplit : mangoldtSum f n = (∑ p ∈ Ioc 0 n with p.Prime, (log p : ℂ) * f p) +
      ∑ m ∈ Ioc 0 n with ¬ m.Prime, (Λ m : ℂ) * f m := by
    rw [mangoldtSum, ← sum_filter_add_sum_filter_not (Ioc 0 n) Nat.Prime]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    rw [vonMangoldt_apply_prime (mem_filter.mp hp).2]
  rw [hsplit, primeSum, mul_sum, ← sub_sub, ← sum_sub_distrib]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · calc ‖∑ p ∈ Ioc 0 n with p.Prime, ((log n : ℂ) * f p - (log p : ℂ) * f p)‖
        ≤ ∑ p ∈ Ioc 0 n with p.Prime, (log n - log p) := by
          refine norm_sum_le_of_le _ fun p hp => ?_
          obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
          have hpos : (0:ℝ) < p := by exact_mod_cast hp2.pos
          have hle : log p ≤ log n :=
            log_le_log hpos (by exact_mod_cast (mem_Ioc.mp hp1).2)
          rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.mpr hle)]
          exact mul_le_of_le_one_right (sub_nonneg.mpr hle) (hf p)
      _ = (n.primeCounting : ℝ) * log n - θ n := by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_primes_Ioc, theta_natCast]
  · rw [psi_sub_theta_natCast]
    refine norm_sum_le_of_le _ fun m _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_right vonMangoldt_nonneg (hf m)

/-- The Selberg weighted analogue of `norm_log_mul_primeSum_sub_mangoldtSum_le`. -/
theorem norm_log_sq_mul_primeSum_sub_selbergSum_le {f : ℕ → ℂ} (hf : ∀ m, ‖f m‖ ≤ 1) (n : ℕ) :
    ‖((log n) ^ 2 : ℝ) * primeSum f n - selbergSum f n‖ ≤
      2 * log n * ((n.primeCounting : ℝ) * log n - θ n) + log n * (ψ n - θ n) := by
  have hsplit : selbergSum f n = (∑ p ∈ Ioc 0 n with p.Prime, (((log p) ^ 2 : ℝ) : ℂ) * f p) +
      ∑ m ∈ Ioc 0 n with ¬ m.Prime, ((Λ m * log m : ℝ) : ℂ) * f m := by
    rw [selbergSum, ← sum_filter_add_sum_filter_not (Ioc 0 n) Nat.Prime]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    rw [vonMangoldt_apply_prime (mem_filter.mp hp).2, sq]
  have hn0 : 0 ≤ log (n : ℝ) := log_natCast_nonneg n
  rw [hsplit, primeSum, mul_sum, ← sub_sub, ← sum_sub_distrib]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · calc ‖∑ p ∈ Ioc 0 n with p.Prime,
            ((((log n) ^ 2 : ℝ) : ℂ) * f p - (((log p) ^ 2 : ℝ) : ℂ) * f p)‖
        ≤ ∑ p ∈ Ioc 0 n with p.Prime, 2 * log n * (log n - log p) := by
          refine norm_sum_le_of_le _ fun p hp => ?_
          obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
          have hpos : (0:ℝ) < p := by exact_mod_cast hp2.pos
          have hle : log p ≤ log n :=
            log_le_log hpos (by exact_mod_cast (mem_Ioc.mp hp1).2)
          have hp0 : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
          have hsq : 0 ≤ (log n) ^ 2 - (log p) ^ 2 := by nlinarith
          rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_of_nonneg hsq]
          calc ((log n) ^ 2 - (log p) ^ 2) * ‖f p‖ ≤ ((log n) ^ 2 - (log p) ^ 2) * 1 :=
                mul_le_mul_of_nonneg_left (hf p) hsq
            _ ≤ 2 * log n * (log n - log p) := by nlinarith
      _ = 2 * log n * ((n.primeCounting : ℝ) * log n - θ n) := by
          rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, card_primes_Ioc,
            theta_natCast]
  · rw [psi_sub_theta_natCast, mul_sum]
    refine norm_sum_le_of_le _ fun m hm => ?_
    have hm1 := mem_Ioc.mp (mem_filter.mp hm).1
    have hpos : (0:ℝ) < m := by exact_mod_cast hm1.1
    have hle : log m ≤ log n := log_le_log hpos (by exact_mod_cast hm1.2)
    have hm0 : 0 ≤ log (m : ℝ) := log_natCast_nonneg m
    have hΛ : 0 ≤ Λ m := vonMangoldt_nonneg
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hΛ hm0)]
    calc Λ m * log m * ‖f m‖ ≤ Λ m * log m * 1 :=
          mul_le_mul_of_nonneg_left (hf m) (mul_nonneg hΛ hm0)
      _ ≤ log n * Λ m := by nlinarith

/-- The prime number theorem in the form `ψ(n) / n → 1` along the naturals. -/
theorem tendsto_psi_div : Tendsto (fun n : ℕ => ψ n / n) atTop (𝓝 1) := by
  have hw := (tendsto_add_atTop_iff_nat 1).mpr WeakPNT
  have hn := tendsto_natCast_div_add_atTop (1 : ℝ)
  convert (hw.div hn (by norm_num)).congr' ?_ using 1
  · simp
  filter_upwards [eventually_gt_atTop 0] with n hn'
  have heq : cumsum (⇑Λ) (n + 1) = ψ n := by
    rw [psi_eq_sum_Icc, Nat.floor_natCast, cumsum, Nat.range_succ_eq_Icc_zero]
  have hpos : (0:ℝ) < n := by exact_mod_cast hn'
  simp only [Pi.div_apply, heq]
  push_cast
  field_simp

private theorem tendsto_psi_sub_theta_div :
    Tendsto (fun n : ℕ => (ψ n - θ n) / n) atTop (𝓝 0) :=
  PrimeCounts.isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem tendsto_primeCounting_mul_log_sub_theta_div :
    Tendsto (fun n : ℕ => ((n.primeCounting : ℝ) * log n - θ n) / n) atTop (𝓝 0) := by
  have h := PrimeCounts.isLittleO_primeCounting_mul_log_sub_theta.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Function.comp_def] using h

/-- The prime number theorem in the form `π(n) log n / n → 1`. -/
theorem tendsto_primeCounting_mul_log_div :
    Tendsto (fun n : ℕ => (n.primeCounting : ℝ) * log n / n) atTop (𝓝 1) := by
  have h := (tendsto_primeCounting_mul_log_sub_theta_div.add tendsto_psi_div).sub
    tendsto_psi_sub_theta_div
  convert h.congr (fun n => ?_) using 1
  · norm_num
  ring

private theorem primesBelow_succ (n : ℕ) : (n + 1).primesBelow = {p ∈ Ioc 0 n | p.Prime} := by
  ext p
  simp only [Nat.mem_primesBelow, mem_filter, mem_Ioc, Nat.lt_succ_iff]
  exact ⟨fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

/-- If `log n · ∑_{p ≤ n} f(p) = o(n)` then the prime mean of `f` tends to zero. -/
theorem primeMean_tendsto_zero_of_log_mul {f : ℕ → ℂ}
    (h : Tendsto (fun n : ℕ => (log n : ℂ) * primeSum f n / n) atTop (𝓝 0)) :
    Tendsto (fun N => primeMean N f) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hπ := (Complex.continuous_ofReal.tendsto _).comp tendsto_primeCounting_mul_log_div
  have lim := h.div hπ (by norm_num)
  rw [zero_div] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hlog : (log n : ℂ) ≠ 0 := by
    have : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
    exact_mod_cast this.ne'
  simp only [Pi.div_apply, Function.comp_apply, primeMean, primesBelow_succ, primeSum]
  rw [show ((#{p ∈ Ioc 0 n | p.Prime} : ℕ) : ℂ) = (n.primeCounting : ℂ) by
    exact_mod_cast card_primes_Ioc n]
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
  field_simp

/-- Cancellation of the von Mangoldt weighted sums of a bounded sequence implies
that its prime mean tends to zero. -/
theorem primeMean_tendsto_zero_of_mangoldtSum {f : ℕ → ℂ} (hf : ∀ m, ‖f m‖ ≤ 1)
    (h : Tendsto (fun n : ℕ => mangoldtSum f n / n) atTop (𝓝 0)) :
    Tendsto (fun N => primeMean N f) atTop (𝓝 0) := by
  apply primeMean_tendsto_zero_of_log_mul
  have herr : Tendsto (fun n : ℕ => ((log n : ℂ) * primeSum f n - mangoldtSum f n) / n)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ =>
      (((n.primeCounting : ℝ) * log n - θ n) + (ψ n - θ n)) / n)
    · intro n
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (norm_log_mul_primeSum_sub_mangoldtSum_le hf n)
        (Nat.cast_nonneg n)
    · simpa [add_div] using
        tendsto_primeCounting_mul_log_sub_theta_div.add tendsto_psi_sub_theta_div
  have := herr.add h
  rw [add_zero] at this
  refine this.congr fun n => ?_
  ring

/-- Cancellation of the Selberg weighted sums of a bounded sequence implies that
its prime mean tends to zero. -/
theorem primeMean_tendsto_zero_of_selbergSum {f : ℕ → ℂ} (hf : ∀ m, ‖f m‖ ≤ 1)
    (h : Tendsto (fun n : ℕ => selbergSum f n / ((n : ℝ) * log n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N => primeMean N f) atTop (𝓝 0) := by
  apply primeMean_tendsto_zero_of_log_mul
  have herr : Tendsto (fun n : ℕ =>
      ((((log n) ^ 2 : ℝ) : ℂ) * primeSum f n - selbergSum f n) / ((n : ℝ) * log n : ℝ))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n : ℕ =>
      2 * (((n.primeCounting : ℝ) * log n - θ n) / n) + (ψ n - θ n) / n)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlog : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (mul_pos hn0 hlog).le]
      rw [div_le_iff₀ (mul_pos hn0 hlog)]
      refine (norm_log_sq_mul_primeSum_sub_selbergSum_le hf n).trans (le_of_eq ?_)
      field_simp
    · simpa using (tendsto_primeCounting_mul_log_sub_theta_div.const_mul 2).add
        tendsto_psi_sub_theta_div
  have := herr.add h
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hlog : (log n : ℂ) ≠ 0 := by
    have : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
    exact_mod_cast this.ne'
  rw [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
  field_simp
  ring

/-- Cancellation of the von Mangoldt weighted exponential sums at every irrational
frequency. -/
def WeightedCancellation : Prop := ∀ α : ℝ, Irrational α →
  Tendsto (fun n : ℕ => mangoldtSum (fun m => phase (α * m)) n / n) atTop (𝓝 0)

/-- Cancellation of the Selberg weighted exponential sums at every irrational
frequency. -/
def SelbergCancellation : Prop := ∀ α : ℝ, Irrational α →
  Tendsto (fun n : ℕ => selbergSum (fun m => phase (α * m)) n / ((n : ℝ) * log n : ℝ))
    atTop (𝓝 0)

/-- Transfer from von Mangoldt weights to the unweighted prime mean. -/
theorem primeCancellation_of_weighted (h : WeightedCancellation) : PrimeCancellation :=
  fun α hα => primeMean_tendsto_zero_of_mangoldtSum (fun _ => (norm_phase _).le) (h α hα)

/-- Transfer from Selberg weights to the unweighted prime mean. -/
theorem primeCancellation_of_selberg (h : SelbergCancellation) : PrimeCancellation :=
  fun α hα => primeMean_tendsto_zero_of_selbergSum (fun _ => (norm_phase _).le) (h α hα)

end DyadicSign.PrimeRotation
