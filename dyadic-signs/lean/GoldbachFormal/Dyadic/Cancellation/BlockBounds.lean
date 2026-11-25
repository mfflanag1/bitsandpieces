import GoldbachFormal.Dyadic.Cancellation.BrunTitchmarsh
import GoldbachFormal.Dyadic.Cancellation.Grid

/-!
# Quantitative bounds for one block

A block `(A, A + H]` with `H = ⌊A/s⌋ + 1` and common range `X = ⌊N/(A + H)⌋` is
admissible for the sieve level `Z` when both `A` and `X` are at least `s Z⁸` and
`Z ≥ 16 (2 s + 1)`. Under these conditions the three intervals in the block
estimate lie in the Brun–Titchmarsh regime. The bilinear sum over the block is then
`O(N log q / (s √q))` for `q² ≤ Z`, and for any `q` it is bounded with the trivial
count of a residue class.
-/

open Finset
open ArithmeticFunction hiding log

namespace DyadicSign.PrimeRotation

/-- Admissibility of a block for the sieve level `Z`. -/
structure BlockData (N s A Z : ℕ) : Prop where
  hs : 2 ≤ s
  hZ128 : 128 ≤ Z
  hZs : 16 * (2 * s + 1) ≤ Z
  hA : s * Z ^ 8 ≤ A
  hX : s * Z ^ 8 ≤ N / (A + (A / s + 1))

/-- Total von Mangoldt mass of an interval in the Brun–Titchmarsh regime. -/
theorem bt_total (x H Z : ℕ) (hZ128 : 128 ≤ Z) (hZH : Z ^ 8 ≤ H)
    (hxH : 16 * (x + H) ≤ Z * H) : ∑ n ∈ Ioc x (x + H), Λ n ≤ 41 * (H:ℝ) := by
  have h := bt_regime (q := 1) one_pos 0 x H Z (by omega) hZ128 hZH hxH
  have hfil : {n ∈ Ioc x (x + H) | n ≡ 0 [MOD 1]} = Ioc x (x + H) :=
    filter_true_of_mem fun n _ => Nat.modEq_one
  rw [hfil] at h
  simpa using h

namespace BlockData

variable {N s A Z : ℕ} (b : BlockData N s A Z)
include b

theorem s_pos : 0 < s := by have := b.hs; omega

theorem Z8_pos : 0 < Z ^ 8 := Nat.pow_pos (by have := b.hZ128; omega)

theorem s_le_A : s ≤ A := (Nat.le_mul_of_pos_right s b.Z8_pos).trans b.hA

theorem A_pos : 0 < A := lt_of_lt_of_le b.s_pos b.s_le_A

theorem Z8_le_H : Z ^ 8 ≤ A / s + 1 := by
  have h : Z ^ 8 ≤ A / s := (Nat.le_div_iff_mul_le b.s_pos).mpr (by rw [mul_comm]; exact b.hA)
  omega

theorem A_lt : A < s * (A / s + 1) := Nat.lt_mul_div_succ A b.s_pos

theorem regime_m : 16 * (A + (A / s + 1)) ≤ Z * (A / s + 1) := by
  have h1 := b.A_lt
  have h2 := b.hZs
  have h3 : A + (A / s + 1) ≤ (s + 1) * (A / s + 1) := by
    rw [add_mul, one_mul]
    omega
  calc 16 * (A + (A / s + 1)) ≤ 16 * ((s + 1) * (A / s + 1)) := Nat.mul_le_mul_left 16 h3
    _ = (16 * (s + 1)) * (A / s + 1) := by ring
    _ ≤ Z * (A / s + 1) := Nat.mul_le_mul_right _ (by omega)

theorem Z8_le_X : Z ^ 8 ≤ N / (A + (A / s + 1)) :=
  (Nat.le_mul_of_pos_left (Z ^ 8) b.s_pos).trans b.hX

theorem regime_n : 16 * (0 + N / (A + (A / s + 1))) ≤ Z * (N / (A + (A / s + 1))) := by
  rw [zero_add]
  exact Nat.mul_le_mul_right _ (by have := b.hZ128; omega)

theorem X_le : N / (A + (A / s + 1)) ≤ N / A :=
  Nat.div_le_div_left (Nat.le_add_right _ _) b.A_pos

theorem X_div_le : N / (A + (A / s + 1)) / s ≤ N / A - N / (A + (A / s + 1)) := by
  set H := A / s + 1 with hH
  set X := N / (A + H) with hX
  have hA0 := b.A_pos
  have h1 : (A + H) * X ≤ N := Nat.mul_div_le N (A + H)
  have h2 : X + H * X / A ≤ N / A := by
    have h3 : (A * X + H * X) / A = X + H * X / A := Nat.mul_add_div hA0 X (H * X)
    rw [← h3]
    exact Nat.div_le_div_right (by rw [← add_mul]; exact h1)
  have h4 : X / s ≤ H * X / A := by
    rw [Nat.le_div_iff_mul_le hA0]
    calc X / s * A ≤ X / s * (s * H) := Nat.mul_le_mul_left _ b.A_lt.le
      _ = (X / s * s) * H := by ring
      _ ≤ X * H := Nat.mul_le_mul_right _ (Nat.div_mul_le_self X s)
      _ = H * X := mul_comm _ _
  omega

theorem Z8_le_Hn : Z ^ 8 ≤ N / A - N / (A + (A / s + 1)) := by
  have h : Z ^ 8 ≤ N / (A + (A / s + 1)) / s :=
    (Nat.le_div_iff_mul_le b.s_pos).mpr (by rw [mul_comm]; exact b.hX)
  exact h.trans b.X_div_le

theorem regime_r : 16 * (N / (A + (A / s + 1)) + (N / A - N / (A + (A / s + 1)))) ≤
    Z * (N / A - N / (A + (A / s + 1))) := by
  set X := N / (A + (A / s + 1)) with hX
  set Hn := N / A - X with hHn
  have h1 : X < s * (X / s + 1) := Nat.lt_mul_div_succ X b.s_pos
  have h2 : X / s ≤ Hn := b.X_div_le
  have h3 : 1 ≤ Hn := (Nat.succ_le_of_lt b.Z8_pos).trans b.Z8_le_Hn
  have h4 : s * (X / s + 1) ≤ 2 * s * Hn := by
    calc s * (X / s + 1) ≤ s * (Hn + Hn) := Nat.mul_le_mul_left s (by omega)
      _ = 2 * s * Hn := by ring
  have h5 : X + Hn ≤ (2 * s + 1) * Hn := by
    rw [add_mul, one_mul]
    omega
  calc 16 * (X + Hn) ≤ 16 * ((2 * s + 1) * Hn) := Nat.mul_le_mul_left 16 h5
    _ = (16 * (2 * s + 1)) * Hn := by ring
    _ ≤ Z * Hn := Nat.mul_le_mul_right _ b.hZs

/-- The block length is at most `2A/s`. -/
theorem H_le : ((A / s + 1 : ℕ) : ℝ) ≤ 2 * (A:ℝ) / s := by
  have hsR : (0:ℝ) < s := by exact_mod_cast b.s_pos
  have h1 : ((A / s : ℕ) : ℝ) ≤ (A:ℝ) / s := Nat.cast_div_le
  have h2 : (1:ℝ) ≤ (A:ℝ) / s := by
    rw [le_div_iff₀ hsR, one_mul]
    exact_mod_cast b.s_le_A
  push_cast
  have h3 : 2 * (A:ℝ) / s = (A:ℝ) / s + (A:ℝ) / s := by ring
  linarith

omit b in
theorem A_mul_X_le : (A:ℝ) * ((N / (A + (A / s + 1)) : ℕ) : ℝ) ≤ N := by
  have h1 : (A + (A / s + 1)) * (N / (A + (A / s + 1))) ≤ N := Nat.mul_div_le N _
  have h2 : A * (N / (A + (A / s + 1))) ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans h1
  exact_mod_cast h2

/-- The area of the block is at most `2N/s`. -/
theorem H_mul_X_le :
    ((A / s + 1 : ℕ) : ℝ) * ((N / (A + (A / s + 1)) : ℕ) : ℝ) ≤ 2 * (N:ℝ) / s := by
  have hsR : (0:ℝ) < s := by exact_mod_cast b.s_pos
  have hX0 : (0:ℝ) ≤ ((N / (A + (A / s + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ((A / s + 1 : ℕ) : ℝ) * ((N / (A + (A / s + 1)) : ℕ) : ℝ)
      ≤ (2 * (A:ℝ) / s) * ((N / (A + (A / s + 1)) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right b.H_le hX0
    _ = 2 * ((A:ℝ) * ((N / (A + (A / s + 1)) : ℕ) : ℝ)) / s := by ring
    _ ≤ 2 * (N:ℝ) / s := by
        apply div_le_div_of_nonneg_right _ hsR.le
        linarith [A_mul_X_le (N := N) (s := s) (A := A)]

/-- The short interval of `n` has length at most `3X/s`. -/
theorem Hn_le : ((N / A - N / (A + (A / s + 1)) : ℕ) : ℝ) ≤
    3 * ((N / (A + (A / s + 1)) : ℕ) : ℝ) / s := by
  set H := A / s + 1 with hH
  set X := N / (A + H) with hX
  have hsR : (0:ℝ) < s := by exact_mod_cast b.s_pos
  have haR : (0:ℝ) < A := by exact_mod_cast b.A_pos
  have hXle : X ≤ N / A := b.X_le
  have hcast : ((N / A - X : ℕ) : ℝ) = ((N / A : ℕ) : ℝ) - X := Nat.cast_sub hXle
  have h1 : ((N / A : ℕ) : ℝ) ≤ (N:ℝ) / A := Nat.cast_div_le
  have h2 : (N:ℝ) < ((A:ℝ) + H) * ((X:ℝ) + 1) := by
    have : N < (A + H) * (X + 1) := Nat.lt_mul_div_succ N (Nat.add_pos_left b.A_pos _)
    exact_mod_cast this
  have h3 : (H:ℝ) ≤ 2 * (A:ℝ) / s := b.H_le
  have h4 : (N:ℝ) / A < ((X:ℝ) + 1) * (1 + 2 / s) := by
    rw [div_lt_iff₀ haR]
    have h5 : (A:ℝ) + H ≤ A * (1 + 2 / s) := by
      have : (A:ℝ) * (1 + 2 / s) = A + 2 * (A:ℝ) / s := by ring
      linarith
    have hX1 : (0:ℝ) ≤ (X:ℝ) + 1 := by positivity
    calc (N:ℝ) < ((A:ℝ) + H) * ((X:ℝ) + 1) := h2
      _ ≤ (A * (1 + 2 / s)) * ((X:ℝ) + 1) := mul_le_mul_of_nonneg_right h5 hX1
      _ = ((X:ℝ) + 1) * (1 + 2 / s) * A := by ring
  have h6 : (s:ℝ) + 2 ≤ X := by
    have h7 : s * 128 ^ 8 ≤ s * Z ^ 8 :=
      Nat.mul_le_mul_left s (Nat.pow_le_pow_left b.hZ128 8)
    have h8 : s + 2 ≤ s * 128 ^ 8 := by
      have := b.hs
      omega
    have : s + 2 ≤ X := h8.trans (h7.trans b.hX)
    exact_mod_cast this
  rw [hcast]
  have h9 : ((X:ℝ) + 1) * (1 + 2 / s) - X = 1 + 2 / s + 2 * (X:ℝ) / s := by ring
  have h10 : 1 + 2 / (s:ℝ) ≤ (X:ℝ) / s := by
    rw [le_div_iff₀ hsR]
    have : (1 + 2 / (s:ℝ)) * s = s + 2 := by field_simp
    linarith
  have h11 : 3 * (X:ℝ) / s = (X:ℝ) / s + 2 * (X:ℝ) / s := by ring
  linarith

/-- Mass of the block. -/
theorem massA_le : ∑ m ∈ Ioc A (A + (A / s + 1)), Λ m ≤ 41 * ((A / s + 1 : ℕ) : ℝ) :=
  bt_total A (A / s + 1) Z b.hZ128 b.Z8_le_H b.regime_m

/-- Mass of the common range. -/
theorem massB_le : ∑ n ∈ Ioc 0 (N / (A + (A / s + 1))), Λ n ≤
    41 * ((N / (A + (A / s + 1)) : ℕ) : ℝ) := by
  have h := bt_total 0 (N / (A + (A / s + 1))) Z b.hZ128 b.Z8_le_X b.regime_n
  rwa [zero_add] at h

/-- Mass of the short interval of `n`. -/
theorem massR_le : ∑ n ∈ Ioc (N / (A + (A / s + 1))) (N / A), Λ n ≤
    123 * ((N / (A + (A / s + 1)) : ℕ) : ℝ) / s := by
  have h := bt_total (N / (A + (A / s + 1))) (N / A - N / (A + (A / s + 1))) Z b.hZ128
    b.Z8_le_Hn b.regime_r
  rw [Nat.add_sub_cancel' b.X_le] at h
  have h2 := b.Hn_le
  have h3 : 123 * ((N / (A + (A / s + 1)) : ℕ) : ℝ) / s =
      41 * (3 * ((N / (A + (A / s + 1)) : ℕ) : ℝ) / s) := by ring
  rw [h3]
  linarith

end BlockData

theorem sum_filter_mod_le (S : Finset ℕ) (q u : ℕ) :
    ∑ m ∈ S with m % q = u, Λ m ≤ ∑ m ∈ S with m ≡ u [MOD q], Λ m := by
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => vonMangoldt_nonneg
  intro m hm
  obtain ⟨h1, h2⟩ := mem_filter.mp hm
  refine mem_filter.mpr ⟨h1, ?_⟩
  show m % q = u % q
  rw [← h2, Nat.mod_mod]

/-- The block estimate with the three masses bounded by Brun–Titchmarsh. -/
theorem norm_block_common_le {N s A Z : ℕ} (b : BlockData N s A Z) {α : ℝ} {r : ℚ} {τ : ℝ}
    (hr : |α - r| ≤ τ) (Γ₁ Γ₂ : ℝ) (hΓ₁ : 0 ≤ Γ₁) (hΓ₂ : 0 ≤ Γ₂)
    (h₁ : ∀ u, ∑ m ∈ Ioc A (A + (A / s + 1)) with m % r.den = u, Λ m ≤ Γ₁)
    (h₂ : ∀ v, ∑ n ∈ Ioc 0 (N / (A + (A / s + 1))) with n % r.den = v, Λ n ≤ Γ₂) :
    ‖∑ m ∈ Ioc A (A + (A / s + 1)), rowII α N m‖ ≤
      √(r.den * (Γ₁ * (41 * ((A / s + 1 : ℕ) : ℝ))) *
          (Γ₂ * (41 * ((N / (A + (A / s + 1)) : ℕ) : ℝ))))
        + 10086 * N / s ^ 2 + 13448 * Real.pi * τ * N ^ 2 / s ^ 2 := by
  have hτ : 0 ≤ τ := (abs_nonneg _).trans hr
  have hsR : (0:ℝ) < s := by exact_mod_cast b.s_pos
  have hbase := norm_block_le hr b.A_pos Γ₁ Γ₂ h₁ h₂
  have hA := b.massA_le
  have hB := b.massB_le
  have hR := b.massR_le
  have hHX := b.H_mul_X_le
  set h := ((A / s + 1 : ℕ) : ℝ) with hh
  set x := ((N / (A + (A / s + 1)) : ℕ) : ℝ) with hx
  set mA := ∑ m ∈ Ioc A (A + (A / s + 1)), Λ m with hmA
  set mB := ∑ n ∈ Ioc 0 (N / (A + (A / s + 1))), Λ n with hmB
  set mR := ∑ n ∈ Ioc (N / (A + (A / s + 1))) (N / A), Λ n with hmR
  have hh0 : 0 ≤ h := Nat.cast_nonneg _
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hmA0 : 0 ≤ mA := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have hmB0 : 0 ≤ mB := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have hmR0 : 0 ≤ mR := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hdiff : (((A + (A / s + 1) : ℕ)) : ℝ) - A = h := by
    rw [hh]
    push_cast
    ring
  rw [hdiff] at hbase
  have hq0 : (0:ℝ) ≤ r.den := Nat.cast_nonneg _
  have hsqrt : √(r.den * (Γ₁ * mA) * (Γ₂ * mB)) ≤
      √(r.den * (Γ₁ * (41 * h)) * (Γ₂ * (41 * x))) := by
    apply Real.sqrt_le_sqrt
    apply mul_le_mul _ (mul_le_mul_of_nonneg_left hB hΓ₂) (mul_nonneg hΓ₂ hmB0) (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA hΓ₁) hq0
  have hE1 : mA * mR ≤ 10086 * N / s ^ 2 := by
    calc mA * mR ≤ (41 * h) * (123 * x / s) := mul_le_mul hA hR hmR0 (by positivity)
      _ = 5043 * (h * x) / s := by ring
      _ ≤ 5043 * (2 * N / s) / s :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hHX (by norm_num)) hsR.le
      _ = 10086 * N / s ^ 2 := by ring
  have hE2 : 2 * Real.pi * τ * h * x * (mA * mB) ≤ 13448 * Real.pi * τ * N ^ 2 / s ^ 2 := by
    have h1 : mA * mB ≤ (41 * h) * (41 * x) := mul_le_mul hA hB hmB0 (by positivity)
    have hpi : 0 ≤ 2 * Real.pi * τ * h * x := by positivity
    have h2 : (h * x) ^ 2 ≤ (2 * N / s) ^ 2 := pow_le_pow_left₀ (by positivity) hHX 2
    calc 2 * Real.pi * τ * h * x * (mA * mB) ≤ 2 * Real.pi * τ * h * x * ((41 * h) * (41 * x)) :=
          mul_le_mul_of_nonneg_left h1 hpi
      _ = 3362 * Real.pi * τ * (h * x) ^ 2 := by ring
      _ ≤ 3362 * Real.pi * τ * (2 * N / s) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 13448 * Real.pi * τ * N ^ 2 / s ^ 2 := by ring
  linarith

/-- The block estimate for a denominator small compared with the sieve level. -/
theorem norm_block_small_le {N s A Z : ℕ} (b : BlockData N s A Z) {α : ℝ} {r : ℚ} {τ : ℝ}
    (hr : |α - r| ≤ τ) (hZq : r.den ^ 2 ≤ Z) :
    ‖∑ m ∈ Ioc A (A + (A / s + 1)), rowII α N m‖ ≤
      3362 * (2 * Real.log r.den + 1) * N / (s * √(r.den : ℝ))
        + 10086 * N / s ^ 2 + 13448 * Real.pi * τ * N ^ 2 / s ^ 2 := by
  have hq : 0 < r.den := r.den_pos
  have hqR : (0:ℝ) < r.den := by exact_mod_cast hq
  have hsR : (0:ℝ) < s := by exact_mod_cast b.s_pos
  set cq := 2 * Real.log (r.den : ℝ) + 1 with hcq
  have hcq0 : 0 < cq := by
    have := Real.log_natCast_nonneg r.den
    linarith
  set h := ((A / s + 1 : ℕ) : ℝ) with hh
  set x := ((N / (A + (A / s + 1)) : ℕ) : ℝ) with hx
  have hh0 : 0 ≤ h := Nat.cast_nonneg _
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have h₁ : ∀ u, ∑ m ∈ Ioc A (A + (A / s + 1)) with m % r.den = u, Λ m ≤
      41 * cq * (h / r.den) := fun u =>
    (sum_filter_mod_le _ _ u).trans (bt_regime hq u A (A / s + 1) Z hZq b.hZ128 b.Z8_le_H
      b.regime_m)
  have h₂ : ∀ v, ∑ n ∈ Ioc 0 (N / (A + (A / s + 1))) with n % r.den = v, Λ n ≤
      41 * cq * (x / r.den) := by
    intro v
    have h := (sum_filter_mod_le (Ioc 0 (0 + N / (A + (A / s + 1)))) r.den v).trans
      (bt_regime hq v 0 (N / (A + (A / s + 1))) Z hZq b.hZ128 b.Z8_le_X b.regime_n)
    rwa [zero_add] at h
  have hcommon := norm_block_common_le b hr (41 * cq * (h / r.den)) (41 * cq * (x / r.den))
    (by positivity) (by positivity) h₁ h₂
  have hHX := b.H_mul_X_le
  have hrad : (r.den : ℝ) * (41 * cq * (h / r.den) * (41 * h)) *
      (41 * cq * (x / r.den) * (41 * x)) = (1681 * cq * (h * x)) ^ 2 / r.den := by
    field_simp
    ring
  have hmain : √((r.den : ℝ) * (41 * cq * (h / r.den) * (41 * h)) *
      (41 * cq * (x / r.den) * (41 * x))) ≤ 3362 * cq * N / (s * √(r.den : ℝ)) := by
    rw [hrad, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsq : 0 < √(r.den : ℝ) := Real.sqrt_pos.mpr hqR
    rw [div_le_div_iff₀ hsq (by positivity)]
    have h1 : 1681 * cq * (h * x) ≤ 1681 * cq * (2 * N / s) :=
      mul_le_mul_of_nonneg_left hHX (by positivity)
    calc 1681 * cq * (h * x) * (s * √(r.den : ℝ))
        ≤ 1681 * cq * (2 * N / s) * (s * √(r.den : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 3362 * cq * N * √(r.den : ℝ) := by
          field_simp
          ring
  linarith

/-- The block estimate with the trivial count of a residue class. -/
theorem norm_block_large_le {N s A Z M : ℕ} (b : BlockData N s A Z) {α : ℝ} {r : ℚ} {τ : ℝ}
    (hr : |α - r| ≤ τ) (hM : 0 < M) (hMA : M ≤ A) (hAM : A * M ≤ N) :
    ‖∑ m ∈ Ioc A (A + (A / s + 1)), rowII α N m‖ ≤
      41 * Real.log N * (N / s) * √(4 / (r.den : ℝ) + 4 * s / M + 2 * s * r.den / N)
        + 10086 * N / s ^ 2 + 13448 * Real.pi * τ * N ^ 2 / s ^ 2 := by
  have hq : 0 < r.den := r.den_pos
  have hqR : (0:ℝ) < r.den := by exact_mod_cast hq
  have hsR : (0:ℝ) < s := by exact_mod_cast b.s_pos
  have hs2 : (2:ℝ) ≤ s := by exact_mod_cast b.hs
  have hMR : (0:ℝ) < M := by exact_mod_cast hM
  have hA0 : (0:ℝ) < A := by exact_mod_cast b.A_pos
  set h := ((A / s + 1 : ℕ) : ℝ) with hh
  set x := ((N / (A + (A / s + 1)) : ℕ) : ℝ) with hx
  have hh0 : 0 ≤ h := Nat.cast_nonneg _
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hX1 : 1 ≤ N / (A + (A / s + 1)) := (Nat.succ_le_of_lt b.Z8_pos).trans b.Z8_le_X
  have hAHN : A + (A / s + 1) ≤ N := by
    by_contra hcon
    rw [Nat.div_eq_of_lt (by omega)] at hX1
    omega
  have hNpos : (0:ℝ) < N := by
    have : 0 < N := lt_of_lt_of_le (Nat.add_pos_left b.A_pos _) hAHN
    exact_mod_cast this
  set L := Real.log (N:ℝ) with hL
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg N
  have h₁ : ∀ u, ∑ m ∈ Ioc A (A + (A / s + 1)) with m % r.den = u, Λ m ≤
      (h / r.den + 1) * L := by
    intro u
    refine ((sum_filter_mod_le _ _ u).trans
      (sum_vonMangoldt_modEq_le_trivial hq u A (A / s + 1))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.log_le_log (by exact_mod_cast Nat.add_pos_left b.A_pos _) (by exact_mod_cast hAHN)
  have h₂ : ∀ v, ∑ n ∈ Ioc 0 (N / (A + (A / s + 1))) with n % r.den = v, Λ n ≤
      (x / r.den + 1) * L := by
    intro v
    have h := (sum_filter_mod_le (Ioc 0 (0 + N / (A + (A / s + 1)))) r.den v).trans
      (sum_vonMangoldt_modEq_le_trivial hq v 0 (N / (A + (A / s + 1))))
    rw [zero_add] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Real.log_le_log (by exact_mod_cast hX1) (by exact_mod_cast Nat.div_le_self N _)
  have hcommon := norm_block_common_le b hr ((h / r.den + 1) * L) ((x / r.den + 1) * L)
    (by positivity) (by positivity) h₁ h₂
  have hHX := b.H_mul_X_le
  -- sizes of `h` and `x`
  have hAM' : (A:ℝ) ≤ (N:ℝ) / M := by
    rw [le_div_iff₀ hMR]
    exact_mod_cast hAM
  have hhle : h ≤ (N:ℝ) / M := by
    have h1 := b.H_le
    have h2 : 2 * (A:ℝ) / s ≤ A := by
      rw [div_le_iff₀ hsR]
      nlinarith
    linarith
  have hxle : x ≤ (N:ℝ) / M := by
    have h1 : x ≤ (N:ℝ) / A := by
      have : (N / (A + (A / s + 1)) : ℕ) ≤ N / A := b.X_le
      calc x ≤ ((N / A : ℕ) : ℝ) := by
            rw [hx]
            exact Nat.cast_le.mpr this
        _ ≤ (N:ℝ) / A := Nat.cast_div_le
    have h2 : (N:ℝ) / A ≤ (N:ℝ) / M :=
      div_le_div_of_nonneg_left hNpos.le hMR (by exact_mod_cast hMA)
    linarith
  have hrad : (r.den : ℝ) * ((h / r.den + 1) * L * (41 * h)) * ((x / r.den + 1) * L * (41 * x)) =
      (41 * L) ^ 2 * ((h * x) * ((h * x) / r.den + h + x + r.den)) := by
    field_simp
    ring
  have hinner : (h * x) * ((h * x) / r.den + h + x + r.den) ≤
      (N / s) ^ 2 * (4 / (r.den : ℝ) + 4 * s / M + 2 * s * r.den / N) := by
    have hhx0 : 0 ≤ h * x := mul_nonneg hh0 hx0
    have h1 : (h * x) / r.den + h + x + r.den ≤
        (2 * N / s) / r.den + (N:ℝ) / M + (N:ℝ) / M + r.den := by
      have := div_le_div_of_nonneg_right hHX hqR.le
      linarith
    calc (h * x) * ((h * x) / r.den + h + x + r.den)
        ≤ (2 * N / s) * ((2 * N / s) / r.den + (N:ℝ) / M + (N:ℝ) / M + r.den) :=
          mul_le_mul hHX h1 (by positivity) (by positivity)
      _ = (N / s) ^ 2 * (4 / (r.den : ℝ) + 4 * s / M + 2 * s * r.den / N) := by
          field_simp
          ring
  have hmain : √((r.den : ℝ) * ((h / r.den + 1) * L * (41 * h)) *
      ((x / r.den + 1) * L * (41 * x))) ≤
        41 * L * (N / s) * √(4 / (r.den : ℝ) + 4 * s / M + 2 * s * r.den / N) := by
    rw [hrad]
    have h41 : 0 ≤ 41 * L := by positivity
    have hNs : 0 ≤ (N:ℝ) / s := by positivity
    calc √((41 * L) ^ 2 * ((h * x) * ((h * x) / r.den + h + x + r.den)))
        ≤ √((41 * L) ^ 2 * ((N / s) ^ 2 * (4 / (r.den : ℝ) + 4 * s / M + 2 * s * r.den / N))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hinner (sq_nonneg _))
      _ = 41 * L * (N / s) * √(4 / (r.den : ℝ) + 4 * s / M + 2 * s * r.den / N) := by
          rw [← mul_assoc, ← mul_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  linarith

end DyadicSign.PrimeRotation
