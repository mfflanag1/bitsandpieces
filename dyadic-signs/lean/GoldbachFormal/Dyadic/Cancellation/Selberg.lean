import GoldbachFormal.Dyadic.Cancellation.Transfer

/-!
# Selberg's identity for twisted sums

Pointwise `Λ(n) log n + (Λ * Λ)(n) = (μ * log²)(n)`. Summed against an arbitrary
sequence `f` this writes the Selberg weighted sum as a Type I sum with the smooth
weight `log²` minus a bilinear sum over pairs of prime powers.
-/

open Finset
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace DyadicSign.PrimeRotation

/-- The arithmetic function `n ↦ (log n)²`. -/
noncomputable def logSq : ArithmeticFunction ℝ :=
  ArithmeticFunction.log.pmul ArithmeticFunction.log

theorem logSq_apply (n : ℕ) : logSq n = Real.log n ^ 2 := by
  simp [logSq, sq]

/-- Selberg's function `Λ₂ = μ * log²`. -/
noncomputable def lambdaTwo : ArithmeticFunction ℝ := (μ : ArithmeticFunction ℝ) * logSq

/-- Multiplication by `log` is a derivation of the Dirichlet convolution. -/
theorem pmul_log_mul (f g : ArithmeticFunction ℝ) :
    ArithmeticFunction.log.pmul (f * g) =
      ArithmeticFunction.log.pmul f * g + f * ArithmeticFunction.log.pmul g := by
  ext n
  simp only [pmul_apply, mul_apply, ArithmeticFunction.add_apply]
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hx1, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : (x.1 : ℝ) ≠ 0 := by
    rintro h
    have : x.1 = 0 := by exact_mod_cast h
    simp [this] at hx1
    exact hn hx1.symm
  have h2 : (x.2 : ℝ) ≠ 0 := by
    rintro h
    have : x.2 = 0 := by exact_mod_cast h
    simp [this] at hx1
    exact hn hx1.symm
  rw [ArithmeticFunction.log_apply, ArithmeticFunction.log_apply, ArithmeticFunction.log_apply,
    ← hx1, Nat.cast_mul, Real.log_mul h1 h2]
  ring

private theorem pmul_log_zeta :
    ArithmeticFunction.log.pmul (ζ : ArithmeticFunction ℝ) = ArithmeticFunction.log := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp

/-- Selberg's identity `Λ log + Λ * Λ = μ * log²`. -/
theorem selberg_identity :
    ArithmeticFunction.log.pmul Λ + Λ * Λ = lambdaTwo := by
  have h1 : logSq = (ArithmeticFunction.log.pmul Λ + Λ * Λ) * (ζ : ArithmeticFunction ℝ) := by
    rw [logSq]
    nth_rewrite 2 [← vonMangoldt_mul_zeta]
    rw [pmul_log_mul, pmul_log_zeta, add_mul, mul_assoc, vonMangoldt_mul_zeta]
  rw [lambdaTwo, h1, mul_comm (μ : ArithmeticFunction ℝ), mul_assoc, coe_zeta_mul_coe_moebius,
    mul_one]

theorem selberg_identity_apply (n : ℕ) :
    Λ n * Real.log n + (Λ * Λ) n = lambdaTwo n := by
  rw [← selberg_identity]
  simp [pmul_apply, mul_comm]

/-- Twisted Dirichlet hyperbola identity. -/
theorem sum_Ioc_mul_twist (F G : ArithmeticFunction ℝ) (h : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (((F * G) n : ℝ) : ℂ) * h n =
      ∑ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N / d), ((F d : ℝ) : ℂ) * ((G m : ℝ) : ℂ) * h (d * m) := by
  let P := {x ∈ Ioc 0 N ×ˢ Ioc 0 N | x.1 * x.2 ≤ N}
  let φ : ℕ × ℕ → ℂ := fun x => ((F x.1 : ℝ) : ℂ) * ((G x.2 : ℝ) : ℂ) * h (x.1 * x.2)
  have hR : ∑ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N / d), ((F d : ℝ) : ℂ) * ((G m : ℝ) : ℂ) * h (d * m) =
      ∑ x ∈ P, φ x := by
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun d hd => ?_
    rw [← sum_filter]
    refine sum_congr ?_ fun m _ => rfl
    have hd0 : 0 < d := (mem_Ioc.mp hd).1
    ext m
    simp only [mem_Ioc, mem_filter, Nat.le_div_iff_mul_le hd0]
    constructor
    · rintro ⟨h0, hm⟩
      refine ⟨⟨h0, ?_⟩, by rwa [mul_comm]⟩
      exact (Nat.le_mul_of_pos_right m hd0).trans hm
    · rintro ⟨⟨h0, _⟩, hm⟩
      exact ⟨h0, by rwa [mul_comm]⟩
  have hL : ∑ n ∈ Ioc 0 N, (((F * G) n : ℝ) : ℂ) * h n = ∑ x ∈ P, φ x := by
    rw [← sum_fiberwise_of_maps_to (s := P) (t := Ioc 0 N) (g := fun x => x.1 * x.2)]
    · refine sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := (mem_Ioc.mp hn).1.ne'
      have hset : {x ∈ P | x.1 * x.2 = n} = n.divisorsAntidiagonal := by
        ext x
        simp only [P, mem_filter, mem_product, mem_Ioc, Nat.mem_divisorsAntidiagonal]
        constructor
        · rintro ⟨_, hx⟩
          exact ⟨hx, hn0⟩
        · rintro ⟨hx, _⟩
          have h1 : x.1 ≠ 0 := by rintro h0; rw [h0, zero_mul] at hx; exact hn0 hx.symm
          have h2 : x.2 ≠ 0 := by rintro h0; rw [h0, mul_zero] at hx; exact hn0 hx.symm
          have hle : x.1 * x.2 ≤ N := hx ▸ (mem_Ioc.mp hn).2
          refine ⟨⟨⟨⟨Nat.pos_of_ne_zero h1, ?_⟩, ⟨Nat.pos_of_ne_zero h2, ?_⟩⟩, hle⟩, hx⟩
          · exact (Nat.le_mul_of_pos_right x.1 (Nat.pos_of_ne_zero h2)).trans hle
          · exact (Nat.le_mul_of_pos_left x.2 (Nat.pos_of_ne_zero h1)).trans hle
      rw [hset, mul_apply, Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun x hx => ?_
      rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, Complex.ofReal_mul]
    · intro x hx
      obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
      obtain ⟨h1, h2⟩ := mem_product.mp hx1
      exact mem_Ioc.mpr ⟨Nat.mul_pos (mem_Ioc.mp h1).1 (mem_Ioc.mp h2).1, hx2⟩
  rw [hL, hR]

/-- The Type I part of the Selberg weighted sum. -/
noncomputable def typeISum (f : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Ioc 0 N, ((lambdaTwo n : ℝ) : ℂ) * f n

/-- The bilinear part of the Selberg weighted sum. -/
noncomputable def typeIISum (f : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Ioc 0 N, (((Λ * Λ) n : ℝ) : ℂ) * f n

theorem selbergSum_eq (f : ℕ → ℂ) (N : ℕ) :
    selbergSum f N = typeISum f N - typeIISum f N := by
  rw [selbergSum, typeISum, typeIISum, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← selberg_identity_apply]
  push_cast
  ring

theorem typeISum_eq (f : ℕ → ℂ) (N : ℕ) :
    typeISum f N = ∑ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N / d),
      ((μ d : ℤ) : ℂ) * ((Real.log m ^ 2 : ℝ) : ℂ) * f (d * m) := by
  rw [typeISum, lambdaTwo, sum_Ioc_mul_twist]
  refine sum_congr rfl fun d _ => sum_congr rfl fun m _ => ?_
  rw [logSq_apply, intCoe_apply]
  push_cast
  ring

theorem typeIISum_eq (f : ℕ → ℂ) (N : ℕ) :
    typeIISum f N = ∑ m ∈ Ioc 0 N, ∑ n ∈ Ioc 0 (N / m),
      ((Λ m : ℝ) : ℂ) * ((Λ n : ℝ) : ℂ) * f (m * n) := by
  rw [typeIISum, sum_Ioc_mul_twist]

end DyadicSign.PrimeRotation
