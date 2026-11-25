import GoldbachFormal.Dyadic.Cancellation.Arithmetic
import GoldbachFormal.Dyadic.Cancellation.Bilinear

/-!
# The bilinear sum on one block

For `m` in a block `(A, A']` the bilinear part of the Selberg identity is compared
with the same sum over the common range `n ≤ N / A'` and with the drift `e(β m n)`,
`β = α - r`, frozen at `m = A`. What remains is a bilinear form at the rational
frequency `r`, bounded through the mass of single residue classes.
-/

open Finset
open ArithmeticFunction hiding log

namespace DyadicSign.PrimeRotation

/-- The contribution of one value of `m` to the bilinear sum. -/
noncomputable def rowII (α : ℝ) (N m : ℕ) : ℂ :=
  ∑ n ∈ Ioc 0 (N / m), ((Λ m : ℝ) : ℂ) * ((Λ n : ℝ) : ℂ) * phase (α * ((m * n : ℕ) : ℝ))

theorem typeIISum_phase (α : ℝ) (N : ℕ) :
    typeIISum (fun m => phase (α * m)) N = ∑ m ∈ Ioc 0 N, rowII α N m := by
  rw [typeIISum_eq]
  rfl

theorem rowII_eq_zero_of_lt (α : ℝ) {N m : ℕ} (h : N < m) : rowII α N m = 0 := by
  rw [rowII, Nat.div_eq_of_lt h]
  simp

/-- Trivial bound for one row. -/
theorem norm_rowII_le (α : ℝ) (N m : ℕ) :
    ‖rowII α N m‖ ≤ Λ m * ∑ n ∈ Ioc 0 (N / m), Λ n := by
  rw [rowII, mul_sum]
  refine norm_sum_le_of_le _ fun n _ => ?_
  rw [norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg vonMangoldt_nonneg, Real.norm_of_nonneg vonMangoldt_nonneg]

/-- The block estimate. `Γ₁` and `Γ₂` bound the von Mangoldt mass of any residue
class modulo the denominator in the block and in the common range. -/
theorem norm_block_le {α : ℝ} {r : ℚ} {τ : ℝ} (hr : |α - r| ≤ τ) {N A A' : ℕ} (hA : 0 < A)
    (Γ₁ Γ₂ : ℝ)
    (h₁ : ∀ u, ∑ m ∈ Ioc A A' with m % r.den = u, Λ m ≤ Γ₁)
    (h₂ : ∀ v, ∑ n ∈ Ioc 0 (N / A') with n % r.den = v, Λ n ≤ Γ₂) :
    ‖∑ m ∈ Ioc A A', rowII α N m‖ ≤
      √(r.den * (Γ₁ * ∑ m ∈ Ioc A A', Λ m) * (Γ₂ * ∑ n ∈ Ioc 0 (N / A'), Λ n))
        + (∑ m ∈ Ioc A A', Λ m) * (∑ n ∈ Ioc (N / A') (N / A), Λ n)
        + 2 * Real.pi * τ * ((A':ℝ) - A) * ((N / A' : ℕ) : ℝ) *
            ((∑ m ∈ Ioc A A', Λ m) * ∑ n ∈ Ioc 0 (N / A'), Λ n) := by
  set X := N / A' with hX
  set β := α - r with hβ
  have hτ : 0 ≤ τ := (abs_nonneg _).trans hr
  let c : ℕ → ℂ := fun n => ((Λ n : ℝ) : ℂ) * phase (β * A * n)
  let frozen : ℂ := ∑ m ∈ Ioc A A', ∑ n ∈ Ioc 0 X,
    ((Λ m : ℝ) : ℂ) * c n * phase ((r:ℝ) * m * n)
  let drift : ℂ := ∑ m ∈ Ioc A A', ∑ n ∈ Ioc 0 X,
    ((Λ m : ℝ) : ℂ) * ((Λ n : ℝ) : ℂ) *
      (phase ((r:ℝ) * m * n) * phase (β * A * n) * (phase (β * ((m:ℝ) - A) * n) - 1))
  let rest : ℂ := ∑ m ∈ Ioc A A', ∑ n ∈ Ioc X (N / m),
    ((Λ m : ℝ) : ℂ) * ((Λ n : ℝ) : ℂ) * phase (α * ((m * n : ℕ) : ℝ))
  have hdecomp : ∑ m ∈ Ioc A A', rowII α N m = frozen + drift + rest := by
    simp only [frozen, drift, rest, rowII]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨hm1, hm2⟩ := mem_Ioc.mp hm
    have hXm : X ≤ N / m := Nat.div_le_div_left hm2 (by omega)
    rw [← sum_Ioc_consecutive _ (Nat.zero_le X) hXm, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    have hph : phase (α * ((m * n : ℕ) : ℝ)) =
        phase ((r:ℝ) * m * n) * phase (β * A * n) * phase (β * ((m:ℝ) - A) * n) := by
      rw [← phase_add, ← phase_add]
      congr 1
      push_cast
      simp only [hβ]
      ring
    rw [hph]
    simp only [c]
    ring
  have hfrozen : ‖frozen‖ ≤
      √(r.den * (Γ₁ * ∑ m ∈ Ioc A A', Λ m) * (Γ₂ * ∑ n ∈ Ioc 0 X, Λ n)) := by
    have hc : ∀ n, ‖c n‖ ≤ Λ n := by
      intro n
      simp only [c]
      rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
    have h := norm_sq_bilinear_le r (Ioc A A') (Ioc 0 X) (fun m => Λ m) (fun n => Λ n) c
      (fun _ => vonMangoldt_nonneg) hc Γ₁ Γ₂ h₁ h₂
    have h' := Real.abs_le_sqrt h
    rwa [abs_of_nonneg (norm_nonneg _)] at h'
  have hrest : ‖rest‖ ≤ (∑ m ∈ Ioc A A', Λ m) * (∑ n ∈ Ioc X (N / A), Λ n) := by
    rw [sum_mul]
    refine norm_sum_le_of_le _ fun m hm => ?_
    obtain ⟨hm1, hm2⟩ := mem_Ioc.mp hm
    have hmA : N / m ≤ N / A := Nat.div_le_div_left hm1.le hA
    calc ‖∑ n ∈ Ioc X (N / m), ((Λ m : ℝ) : ℂ) * ((Λ n : ℝ) : ℂ) *
            phase (α * ((m * n : ℕ) : ℝ))‖
        ≤ ∑ n ∈ Ioc X (N / m), Λ m * Λ n := by
          refine norm_sum_le_of_le _ fun n _ => ?_
          rw [norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg vonMangoldt_nonneg, Real.norm_of_nonneg vonMangoldt_nonneg]
      _ = Λ m * ∑ n ∈ Ioc X (N / m), Λ n := by rw [mul_sum]
      _ ≤ Λ m * ∑ n ∈ Ioc X (N / A), Λ n :=
          mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
            (Ioc_subset_Ioc_right hmA) fun _ _ _ => vonMangoldt_nonneg) vonMangoldt_nonneg
  have hdrift : ‖drift‖ ≤ 2 * Real.pi * τ * ((A':ℝ) - A) * (X : ℝ) *
      ((∑ m ∈ Ioc A A', Λ m) * ∑ n ∈ Ioc 0 X, Λ n) := by
    rw [sum_mul_sum, mul_sum]
    refine norm_sum_le_of_le _ fun m hm => ?_
    rw [mul_sum]
    refine norm_sum_le_of_le _ fun n hn => ?_
    obtain ⟨hm1, hm2⟩ := mem_Ioc.mp hm
    obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
    have hmA : (0:ℝ) ≤ (m:ℝ) - A := by
      have : (A:ℝ) ≤ m := by exact_mod_cast hm1.le
      linarith
    have hmA' : (m:ℝ) - A ≤ (A':ℝ) - A := by
      have : (m:ℝ) ≤ A' := by exact_mod_cast hm2
      linarith
    have hnX : (n:ℝ) ≤ X := by exact_mod_cast hn2
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hgap : ‖phase (β * ((m:ℝ) - A) * n) - 1‖ ≤ 2 * Real.pi * τ * ((A':ℝ) - A) * X := by
      refine (norm_phase_sub_one_le _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hmA, abs_of_nonneg hn0]
      have h1 : |β| * ((m:ℝ) - A) ≤ τ * ((A':ℝ) - A) :=
        mul_le_mul hr hmA' hmA hτ
      have h2 : |β| * ((m:ℝ) - A) * n ≤ τ * ((A':ℝ) - A) * X :=
        mul_le_mul h1 hnX hn0 (mul_nonneg hτ (hmA.trans hmA'))
      have hpi : 0 ≤ 2 * Real.pi := by positivity
      calc 2 * Real.pi * (|β| * ((m:ℝ) - A) * n) ≤ 2 * Real.pi * (τ * ((A':ℝ) - A) * X) :=
            mul_le_mul_of_nonneg_left h2 hpi
        _ = 2 * Real.pi * τ * ((A':ℝ) - A) * X := by ring
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_phase, norm_phase, one_mul, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg,
      Real.norm_of_nonneg vonMangoldt_nonneg]
    calc Λ m * Λ n * ‖phase (β * ((m:ℝ) - A) * n) - 1‖
        ≤ Λ m * Λ n * (2 * Real.pi * τ * ((A':ℝ) - A) * X) :=
          mul_le_mul_of_nonneg_left hgap (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
      _ = 2 * Real.pi * τ * ((A':ℝ) - A) * X * (Λ m * Λ n) := by ring
  rw [hdecomp]
  calc ‖frozen + drift + rest‖ ≤ ‖frozen‖ + ‖drift‖ + ‖rest‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by linarith

end DyadicSign.PrimeRotation
