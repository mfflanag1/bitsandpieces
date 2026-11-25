import GoldbachFormal.Dyadic.Cancellation.PhaseSums

/-!
# Bilinear forms at a rational frequency

For a reduced fraction `r` with denominator `q`, the phase `e(r m n)` depends only
on the residues of `m` and `n` modulo `q`, and the matrix `e(r u v)` on residues
satisfies a Parseval identity. A bilinear form with nonnegative weights `x` and
coefficients bounded by `y` is therefore bounded by
`q · Γ₁ · (∑ x) · Γ₂ · (∑ y)` in square norm, where `Γ₁`, `Γ₂` bound the mass of
any single residue class.
-/

open Finset
open scoped ComplexConjugate

namespace DyadicSign.PrimeRotation

private theorem neg_le_sin' {y : ℝ} (hy : 0 ≤ y) : -y ≤ Real.sin y := by
  rcases le_total y 1 with h1 | h1
  · have := Real.sin_nonneg_of_nonneg_of_le_pi hy (by linarith [Real.pi_gt_three])
    linarith
  · linarith [Real.neg_one_le_sin y]

private theorem abs_sin_le_abs' (y : ℝ) : |Real.sin y| ≤ |y| := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy, abs_le]
    exact ⟨by linarith [neg_le_sin' hy], Real.sin_le hy⟩
  · have hy' : 0 ≤ -y := by linarith
    rw [abs_of_nonpos hy, abs_le]
    have h1 := Real.sin_le hy'
    have h2 := neg_le_sin' hy'
    rw [Real.sin_neg] at h1 h2
    constructor <;> linarith

theorem norm_phase_sub_one_le (x : ℝ) : ‖phase x - 1‖ ≤ 2 * Real.pi * |x| := by
  have h := Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * x)
  rw [show Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    ring] at h
  rw [phase, h, norm_mul, Real.norm_ofNat, Real.norm_eq_abs,
    show 2 * Real.pi * x / 2 = Real.pi * x by ring]
  have h1 := abs_sin_le_abs' (Real.pi * x)
  rw [abs_mul, abs_of_pos Real.pi_pos] at h1
  linarith

theorem conj_phase (x : ℝ) : conj (phase x) = phase (-x) := by
  unfold phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem eq_round_of_phase_eq_one {x : ℝ} (h : phase x = 1) : x = round x := by
  have h1 := four_mul_abs_sub_round_le x
  rw [h, sub_self, norm_zero] at h1
  have h0 : |x - round x| = 0 := le_antisymm (by linarith) (abs_nonneg _)
  linarith [abs_eq_zero.mp h0]

theorem phase_rat_mul_den (r : ℚ) (j : ℤ) :
    phase ((r:ℝ) * (((r.den : ℤ) * j : ℤ) : ℝ)) = 1 := by
  have hq : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
  have h : (r:ℝ) * (((r.den : ℤ) * j : ℤ) : ℝ) = ((r.num * j : ℤ) : ℝ) := by
    rw [Rat.cast_def]
    push_cast
    field_simp
  rw [h, phase_intCast]

theorem phase_rat_mul_eq_one_iff (r : ℚ) (k : ℤ) :
    phase ((r:ℝ) * k) = 1 ↔ (r.den : ℤ) ∣ k := by
  constructor
  · intro h
    have hx := eq_round_of_phase_eq_one h
    have hq : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
    set n : ℤ := round ((r:ℝ) * k) with hn
    have h1 : (r.num : ℝ) * k = n * r.den := by
      have h2 : (r:ℝ) * k * r.den = (r.num : ℝ) * k := by
        rw [Rat.cast_def]
        field_simp
      rw [← h2, hx]
    have h3 : r.num * k = n * r.den := by exact_mod_cast h1
    have hcop : IsCoprime r.num (r.den : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact r.reduced
    have h4 : (r.den : ℤ) ∣ k * r.num := ⟨n, by rw [mul_comm k, h3, mul_comm]⟩
    exact hcop.symm.dvd_of_dvd_mul_right h4
  · rintro ⟨j, rfl⟩
    exact phase_rat_mul_den r j

/-- Orthogonality of the additive characters modulo the denominator. -/
theorem sum_phase_rat (r : ℚ) (k : ℤ) :
    ∑ u ∈ range r.den, phase ((r:ℝ) * u * k) =
      if (r.den : ℤ) ∣ k then (r.den : ℂ) else 0 := by
  have hpow : ∀ u : ℕ, phase ((r:ℝ) * u * k) = phase ((r:ℝ) * k) ^ u := by
    intro u
    rw [← phase_nat_mul]
    congr 1
    ring
  rw [sum_congr rfl fun u _ => hpow u]
  split_ifs with h
  · rw [(phase_rat_mul_eq_one_iff r k).mpr h]
    simp
  · have hne : phase ((r:ℝ) * k) ≠ 1 := fun h1 => h ((phase_rat_mul_eq_one_iff r k).mp h1)
    rw [geom_sum_eq hne, ← phase_nat_mul]
    have e : ((r.den : ℕ) : ℝ) * ((r:ℝ) * k) = (r:ℝ) * (((r.den : ℤ) * k : ℤ) : ℝ) := by
      push_cast
      ring
    rw [e, phase_rat_mul_den, sub_self, zero_div]

/-- Parseval's identity for the finite Fourier transform modulo the denominator. -/
theorem sum_norm_sq_dft (r : ℚ) (c : ℕ → ℂ) :
    ∑ u ∈ range r.den, ‖∑ v ∈ range r.den, c v * phase ((r:ℝ) * u * v)‖ ^ 2 =
      r.den * ∑ v ∈ range r.den, ‖c v‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hexp : ∀ u : ℕ,
      (((‖∑ v ∈ range r.den, c v * phase ((r:ℝ) * u * v)‖ ^ 2 : ℝ)) : ℂ) =
        ∑ v ∈ range r.den, ∑ v' ∈ range r.den,
          c v * conj (c v') * phase ((r:ℝ) * u * ((((v:ℤ) - (v':ℤ) : ℤ)) : ℝ)) := by
    intro u
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
    refine sum_congr rfl fun v _ => sum_congr rfl fun v' _ => ?_
    rw [map_mul, conj_phase, mul_mul_mul_comm, ← phase_add]
    congr 2
    push_cast
    ring
  have hdiag : ∀ v ∈ range r.den, ∀ v' ∈ range r.den,
      ((r.den : ℤ) ∣ (v:ℤ) - (v':ℤ)) ↔ v = v' := by
    intro v hv v' hv'
    have h1 : (v:ℤ) < r.den := by exact_mod_cast mem_range.mp hv
    have h2 : (v':ℤ) < r.den := by exact_mod_cast mem_range.mp hv'
    have h3 : (0:ℤ) ≤ v := Int.natCast_nonneg v
    have h4 : (0:ℤ) ≤ v' := Int.natCast_nonneg v'
    constructor
    · intro h
      have habs : |(v:ℤ) - (v':ℤ)| < r.den := by
        rw [abs_lt]
        constructor <;> linarith
      have := Int.eq_zero_of_abs_lt_dvd h habs
      exact_mod_cast sub_eq_zero.mp this
    · rintro rfl
      simp
  rw [Complex.ofReal_sum, sum_congr rfl fun u _ => hexp u, sum_comm]
  have hinner : ∀ v ∈ range r.den,
      ∑ u ∈ range r.den, ∑ v' ∈ range r.den,
        c v * conj (c v') * phase ((r:ℝ) * u * ((((v:ℤ) - (v':ℤ) : ℤ)) : ℝ)) =
      ((r.den : ℝ) : ℂ) * (((‖c v‖ ^ 2 : ℝ)) : ℂ) := by
    intro v hv
    rw [sum_comm]
    have hstep : ∀ v' ∈ range r.den,
        ∑ u ∈ range r.den, c v * conj (c v') * phase ((r:ℝ) * u * ((((v:ℤ) - (v':ℤ) : ℤ)) : ℝ)) =
          if v = v' then c v * conj (c v') * (r.den : ℂ) else 0 := by
      intro v' hv'
      rw [← mul_sum, sum_phase_rat]
      by_cases hvv : v = v'
      · rw [if_pos ((hdiag v hv v' hv').mpr hvv), if_pos hvv]
      · rw [if_neg (fun h => hvv ((hdiag v hv v' hv').mp h)), if_neg hvv, mul_zero]
    rw [sum_congr rfl hstep, sum_ite_eq (range r.den) v, if_pos hv, Complex.mul_conj']
    push_cast
    ring
  rw [sum_congr rfl hinner, ← mul_sum]
  push_cast
  rfl

theorem phase_rat_mul_congr (r : ℚ) {s₁ s₂ : ℤ} (h : (r.den : ℤ) ∣ s₁ - s₂) :
    phase ((r:ℝ) * s₁) = phase ((r:ℝ) * s₂) := by
  obtain ⟨j, hj⟩ := h
  have e : (r:ℝ) * s₁ = (r:ℝ) * s₂ + (r:ℝ) * (((r.den : ℤ) * j : ℤ) : ℝ) := by
    rw [← hj]
    push_cast
    ring
  rw [e, phase_add, phase_rat_mul_den, mul_one]

theorem phase_rat_mul_mod (r : ℚ) (m n : ℕ) :
    phase ((r:ℝ) * m * n) =
      phase ((r:ℝ) * ((m % r.den : ℕ) : ℝ) * ((n % r.den : ℕ) : ℝ)) := by
  have hmod : (m % r.den) * (n % r.den) ≡ m * n [MOD r.den] :=
    Nat.ModEq.mul (Nat.mod_modEq m r.den) (Nat.mod_modEq n r.den)
  have hdvd : (r.den : ℤ) ∣ ((m * n : ℕ) : ℤ) - (((m % r.den) * (n % r.den) : ℕ) : ℤ) :=
    (Nat.modEq_iff_dvd).mp hmod
  have h := phase_rat_mul_congr r hdvd
  have e1 : (r:ℝ) * m * n = (r:ℝ) * (((m * n : ℕ) : ℤ) : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_mul]
    ring
  have e2 : (r:ℝ) * ((m % r.den : ℕ) : ℝ) * ((n % r.den : ℕ) : ℝ) =
      (r:ℝ) * ((((m % r.den) * (n % r.den) : ℕ) : ℤ) : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_mul]
    ring
  rw [e1, e2, h]

/-- A bilinear form at a rational frequency only sees residue classes. -/
theorem sum_sum_phase_rat_eq (r : ℚ) (S T : Finset ℕ) (x : ℕ → ℝ) (c : ℕ → ℂ) :
    ∑ m ∈ S, ∑ n ∈ T, (x m : ℂ) * c n * phase ((r:ℝ) * m * n) =
      ∑ u ∈ range r.den, ∑ v ∈ range r.den,
        ((∑ m ∈ S with m % r.den = u, x m : ℝ) : ℂ) *
          (∑ n ∈ T with n % r.den = v, c n) * phase ((r:ℝ) * u * v) := by
  have hq : 0 < r.den := r.den_pos
  have hmapS : ∀ m ∈ S, m % r.den ∈ range r.den := fun m _ => mem_range.mpr (Nat.mod_lt m hq)
  have hmapT : ∀ n ∈ T, n % r.den ∈ range r.den := fun n _ => mem_range.mpr (Nat.mod_lt n hq)
  rw [← sum_fiberwise_of_maps_to hmapS]
  refine sum_congr rfl fun u _ => ?_
  have inner : ∀ m ∈ {m ∈ S | m % r.den = u},
      ∑ n ∈ T, (x m : ℂ) * c n * phase ((r:ℝ) * m * n) =
        ∑ v ∈ range r.den,
          (x m : ℂ) * (∑ n ∈ T with n % r.den = v, c n) * phase ((r:ℝ) * u * v) := by
    intro m hm
    rw [← sum_fiberwise_of_maps_to hmapT]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun n hn => ?_
    rw [phase_rat_mul_mod r m n, (mem_filter.mp hm).2, (mem_filter.mp hn).2]
  rw [sum_congr rfl inner, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [Complex.ofReal_sum, sum_mul, sum_mul]

/-- The bilinear inequality in terms of the mass of single residue classes. -/
theorem norm_sq_bilinear_le (r : ℚ) (S T : Finset ℕ) (x y : ℕ → ℝ) (c : ℕ → ℂ)
    (hx : ∀ m, 0 ≤ x m) (hc : ∀ n, ‖c n‖ ≤ y n) (Γ₁ Γ₂ : ℝ)
    (h₁ : ∀ u, ∑ m ∈ S with m % r.den = u, x m ≤ Γ₁)
    (h₂ : ∀ v, ∑ n ∈ T with n % r.den = v, y n ≤ Γ₂) :
    ‖∑ m ∈ S, ∑ n ∈ T, (x m : ℂ) * c n * phase ((r:ℝ) * m * n)‖ ^ 2 ≤
      r.den * (Γ₁ * ∑ m ∈ S, x m) * (Γ₂ * ∑ n ∈ T, y n) := by
  have hq : 0 < r.den := r.den_pos
  set X : ℕ → ℝ := fun u => ∑ m ∈ S with m % r.den = u, x m with hX
  set C : ℕ → ℂ := fun v => ∑ n ∈ T with n % r.den = v, c n with hC
  set Y : ℕ → ℝ := fun v => ∑ n ∈ T with n % r.den = v, y n with hY
  set F : ℕ → ℂ := fun u => ∑ v ∈ range r.den, C v * phase ((r:ℝ) * u * v) with hF
  have hX0 : ∀ u, 0 ≤ X u := fun u => sum_nonneg fun m _ => hx m
  have hY0 : ∀ v, 0 ≤ Y v := fun v => sum_nonneg fun n _ => (norm_nonneg _).trans (hc n)
  have hCY : ∀ v, ‖C v‖ ≤ Y v := fun v => norm_sum_le_of_le _ fun n _ => hc n
  have hsumX : ∑ u ∈ range r.den, X u = ∑ m ∈ S, x m :=
    sum_fiberwise_of_maps_to (fun m _ => mem_range.mpr (Nat.mod_lt m hq)) x
  have hsumY : ∑ v ∈ range r.den, Y v = ∑ n ∈ T, y n :=
    sum_fiberwise_of_maps_to (fun n _ => mem_range.mpr (Nat.mod_lt n hq)) y
  have hrew : ∑ m ∈ S, ∑ n ∈ T, (x m : ℂ) * c n * phase ((r:ℝ) * m * n) =
      ∑ u ∈ range r.den, (X u : ℂ) * F u := by
    rw [sum_sum_phase_rat_eq]
    refine sum_congr rfl fun u _ => ?_
    simp only [hF]
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by ring
  have hnorm : ‖∑ u ∈ range r.den, (X u : ℂ) * F u‖ ≤ ∑ u ∈ range r.den, X u * ‖F u‖ := by
    refine norm_sum_le_of_le _ fun u _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hX0 u)]
  have hCS : (∑ u ∈ range r.den, X u * ‖F u‖) ^ 2 ≤
      (∑ u ∈ range r.den, X u ^ 2) * ∑ u ∈ range r.den, ‖F u‖ ^ 2 :=
    sum_mul_sq_le_sq_mul_sq _ _ _
  have hXsq : ∑ u ∈ range r.den, X u ^ 2 ≤ Γ₁ * ∑ m ∈ S, x m := by
    rw [← hsumX, mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h₁ u) (hX0 u)
  have hFsq : ∑ u ∈ range r.den, ‖F u‖ ^ 2 ≤ r.den * (Γ₂ * ∑ n ∈ T, y n) := by
    rw [sum_norm_sq_dft]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [← hsumY, mul_sum]
    refine sum_le_sum fun v _ => ?_
    calc ‖C v‖ ^ 2 ≤ Y v ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hCY v) 2
      _ = Y v * Y v := sq _
      _ ≤ Γ₂ * Y v := mul_le_mul_of_nonneg_right (h₂ v) (hY0 v)
  have hXsq0 : 0 ≤ ∑ u ∈ range r.den, X u ^ 2 := sum_nonneg fun u _ => sq_nonneg _
  have hFsq0 : 0 ≤ ∑ u ∈ range r.den, ‖F u‖ ^ 2 := sum_nonneg fun u _ => sq_nonneg _
  rw [hrew]
  calc ‖∑ u ∈ range r.den, (X u : ℂ) * F u‖ ^ 2
      ≤ (∑ u ∈ range r.den, X u * ‖F u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (∑ u ∈ range r.den, X u ^ 2) * ∑ u ∈ range r.den, ‖F u‖ ^ 2 := hCS
    _ ≤ (Γ₁ * ∑ m ∈ S, x m) * (r.den * (Γ₂ * ∑ n ∈ T, y n)) :=
        mul_le_mul hXsq hFsq hFsq0 (hXsq0.trans hXsq)
    _ = r.den * (Γ₁ * ∑ m ∈ S, x m) * (Γ₂ * ∑ n ∈ T, y n) := by ring

end DyadicSign.PrimeRotation
