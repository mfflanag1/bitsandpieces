import GoldbachFormal.Dyadic.Cancellation.Arithmetic
import GoldbachFormal.Dyadic.Cancellation.PhaseSums

/-!
# The Type I sum

For a frequency `α` within `1/((Q+1) q)` of a reduced fraction with denominator
`q`, the sum `∑_{n ≤ N} Λ₂(n) e(α n) = ∑_{d m ≤ N} μ(d) log²(m) e(α d m)` is split
according to `d`.

* `q ∣ d`: the phase is constant in the residue of `d m`, and positivity of
  `Λ₂` bounds the contribution by `O(N log N · log q / q)`.
* `q ∤ d`, `2 d ≤ Q + 1`: the inner sum oscillates; the residues `a d mod q` are
  equidistributed, giving `O((D + q) log q log² N)`.
* `d > D`: trivially `O(N log³(N / D))`.

No bound loses a power of `log N` relative to `N log N` when `q` is small.
-/

open Finset
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace DyadicSign.PrimeRotation

/-- The inner sum of the Type I decomposition. -/
noncomputable def innerI (α : ℝ) (N d : ℕ) : ℂ :=
  ∑ m ∈ Ioc 0 (N / d), ((Real.log m ^ 2 : ℝ) : ℂ) * phase (α * ((d * m : ℕ) : ℝ))

theorem typeISum_phase (α : ℝ) (N : ℕ) :
    typeISum (fun m => phase (α * m)) N = ∑ d ∈ Ioc 0 N, ((μ d : ℤ) : ℂ) * innerI α N d := by
  rw [typeISum_eq]
  refine sum_congr rfl fun d _ => ?_
  rw [innerI, mul_sum]
  exact sum_congr rfl fun m _ => by ring

/-! ### Large divisors -/

theorem sum_Ioc_inv_le_log {D N : ℕ} (hD : 0 < D) (hDN : D ≤ N) :
    ∑ d ∈ Ioc D N, (1 / d : ℝ) ≤ Real.log N - Real.log D := by
  induction N, hDN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ioc_succ_top hn]
    have hn0 : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le hD hn
    have hn1 : (0:ℝ) < (n:ℝ) + 1 := by linarith
    have hstep : (1 / ((n + 1 : ℕ) : ℝ)) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log n := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hn1 hn0)
      rw [Real.log_div hn1.ne' hn0.ne'] at h
      push_cast
      have h2 : 1 - (((n:ℝ) + 1) / n)⁻¹ = 1 / ((n:ℝ) + 1) := by
        rw [inv_div, one_sub_div hn1.ne', add_sub_cancel_left]
      linarith
    linarith

private theorem norm_log_sq_mul_phase_le (m : ℕ) (x L : ℝ) (hL : Real.log m ≤ L) :
    ‖((Real.log m ^ 2 : ℝ) : ℂ) * phase x‖ ≤ L ^ 2 := by
  have h0 : 0 ≤ Real.log (m : ℝ) := Real.log_natCast_nonneg m
  rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ h0 hL 2

/-- Trivial bound for the divisors beyond `D`. -/
theorem typeI_tail_le (α : ℝ) {D N : ℕ} (hD : 0 < D) (hDN : D ≤ N) :
    ∑ d ∈ Ioc D N, ‖innerI α N d‖ ≤ N * Real.log ((N:ℝ) / D) ^ 3 := by
  have hD0 : (0:ℝ) < D := by exact_mod_cast hD
  have hN0 : (0:ℝ) < N := by exact_mod_cast lt_of_lt_of_le hD hDN
  set L := Real.log ((N:ℝ) / D) with hLdef
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hD0]; simpa using (show (D:ℝ) ≤ N by
    exact_mod_cast hDN))
  have hterm : ∀ d ∈ Ioc D N, ‖innerI α N d‖ ≤ N * L ^ 2 * (1 / d : ℝ) := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_Ioc.mp hd
    have hd0 : (0:ℝ) < d := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le D) hd1
    calc ‖innerI α N d‖ ≤ ∑ m ∈ Ioc 0 (N / d), L ^ 2 := by
          refine norm_sum_le_of_le _ fun m hm => ?_
          obtain ⟨hm1, hm2⟩ := mem_Ioc.mp hm
          refine norm_log_sq_mul_phase_le m _ L ?_
          have hmd : m * d ≤ N := (Nat.le_div_iff_mul_le (lt_of_le_of_lt (Nat.zero_le D) hd1)).mp hm2
          have hmD : (m:ℝ) * D ≤ N := by
            have : m * D ≤ N := (Nat.mul_le_mul_left m hd1.le).trans hmd
            exact_mod_cast this
          exact Real.log_le_log (by exact_mod_cast hm1) ((le_div_iff₀ hD0).mpr hmD)
      _ = (N / d : ℕ) * L ^ 2 := by simp
      _ ≤ (N:ℝ) / d * L ^ 2 := mul_le_mul_of_nonneg_right Nat.cast_div_le (sq_nonneg _)
      _ = N * L ^ 2 * (1 / d : ℝ) := by ring
  calc ∑ d ∈ Ioc D N, ‖innerI α N d‖ ≤ ∑ d ∈ Ioc D N, N * L ^ 2 * (1 / d : ℝ) := sum_le_sum hterm
    _ = N * L ^ 2 * ∑ d ∈ Ioc D N, (1 / d : ℝ) := by rw [mul_sum]
    _ ≤ N * L ^ 2 * (Real.log N - Real.log D) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_inv_le_log hD hDN) (by positivity)
    _ = N * L ^ 3 := by
        rw [hLdef, Real.log_div hN0.ne' hD0.ne']
        ring

/-! ### Residues -/

/-- The least nonnegative residue of `a d` modulo `q`. -/
def resid (a : ℤ) (q d : ℕ) : ℕ := ((a * d) % (q : ℤ)).toNat

theorem resid_cast (a : ℤ) {q : ℕ} (hq : 0 < q) (d : ℕ) :
    ((resid a q d : ℕ) : ℤ) = (a * d) % (q : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq.ne'))

theorem resid_lt (a : ℤ) {q : ℕ} (hq : 0 < q) (d : ℕ) : resid a q d < q := by
  have h := Int.emod_lt_of_pos (a * d) (show (0:ℤ) < q by exact_mod_cast hq)
  rw [← resid_cast a hq d] at h
  exact_mod_cast h

theorem resid_ne_zero {a : ℤ} {q : ℕ} (hq : 0 < q) (hcop : IsCoprime a (q : ℤ)) {d : ℕ}
    (hd : ¬ q ∣ d) : resid a q d ≠ 0 := by
  intro h0
  have h1 : (a * d) % (q : ℤ) = 0 := by rw [← resid_cast a hq d, h0]; rfl
  have h2 : (q : ℤ) ∣ (d : ℤ) * a := by
    rw [mul_comm]
    exact Int.dvd_of_emod_eq_zero h1
  exact hd (Int.natCast_dvd_natCast.mp (hcop.symm.dvd_of_dvd_mul_right h2))

theorem resid_inj {a : ℤ} {q : ℕ} (hq : 0 < q) (hcop : IsCoprime a (q : ℤ)) {d₁ d₂ : ℕ}
    (h : resid a q d₁ = resid a q d₂) : d₁ % q = d₂ % q := by
  have h1 : (a * d₁) % (q : ℤ) = (a * d₂) % (q : ℤ) := by
    rw [← resid_cast a hq d₁, ← resid_cast a hq d₂, h]
  have h2 : (q : ℤ) ∣ a * d₂ - a * d₁ := (Int.modEq_iff_dvd).mp h1
  have h3 : (q : ℤ) ∣ ((d₂ : ℤ) - d₁) * a := by
    rw [sub_mul, mul_comm (d₂ : ℤ), mul_comm (d₁ : ℤ)]
    exact h2
  have h4 : (q : ℤ) ∣ (d₂ : ℤ) - d₁ := hcop.symm.dvd_of_dvd_mul_right h3
  exact Int.natCast_modEq_iff.mp ((Int.modEq_iff_dvd).mpr h4)

/-- Each nonzero residue of `a d` occurs for at most `D / q + 1` values `d ≤ D`. -/
theorem sum_resid_le {a : ℤ} {q : ℕ} (hq : 0 < q) (hcop : IsCoprime a (q : ℤ)) (D : ℕ)
    (φ : ℕ → ℝ) (hφ : ∀ t, 0 ≤ φ t) :
    ∑ d ∈ Ioc 0 D with ¬ q ∣ d, φ (resid a q d) ≤ (D / q + 1 : ℕ) * ∑ t ∈ Ioo 0 q, φ t := by
  have hmaps : ∀ d ∈ {d ∈ Ioc 0 D | ¬ q ∣ d}, resid a q d ∈ Ioo 0 q := by
    intro d hd
    exact mem_Ioo.mpr ⟨Nat.pos_of_ne_zero (resid_ne_zero hq hcop (mem_filter.mp hd).2),
      resid_lt a hq d⟩
  rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
  refine sum_le_sum fun t _ => ?_
  have hcard : #{d ∈ {d ∈ Ioc 0 D | ¬ q ∣ d} | resid a q d = t} ≤ D / q + 1 := by
    rw [← card_range (D / q + 1)]
    refine card_le_card_of_injOn (fun d => d / q) ?_ ?_
    · intro d hd
      have hdD := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hd).1).1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hdD))
    · intro d₁ h₁ d₂ h₂ hdiv
      have hr : resid a q d₁ = resid a q d₂ := by
        rw [(mem_filter.mp h₁).2, (mem_filter.mp h₂).2]
      have hmod := resid_inj hq hcop hr
      have e1 := Nat.div_add_mod d₁ q
      have e2 := Nat.div_add_mod d₂ q
      simp only at hdiv
      rw [← e1, ← e2, hdiv, hmod]
  calc ∑ d ∈ {d ∈ Ioc 0 D | ¬ q ∣ d} with resid a q d = t, φ (resid a q d)
      = ∑ d ∈ {d ∈ Ioc 0 D | ¬ q ∣ d} with resid a q d = t, φ t :=
        sum_congr rfl fun d hd => by rw [(mem_filter.mp hd).2]
    _ = (#{d ∈ {d ∈ Ioc 0 D | ¬ q ∣ d} | resid a q d = t} : ℝ) * φ t := by simp
    _ ≤ ((D / q + 1 : ℕ) : ℝ) * φ t :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hφ t)

theorem sum_Ioo_inv_le (q : ℕ) : ∑ t ∈ Ioo 0 q, (1 / t : ℝ) ≤ 1 + Real.log q := by
  rcases Nat.lt_or_ge q 2 with hq | hq
  · have : Ioo 0 q = ∅ := by
      ext t
      simp only [mem_Ioo, notMem_empty, iff_false]
      omega
    rw [this, sum_empty]
    have := Real.log_natCast_nonneg q
    linarith
  · have hset : Ioo 0 q = insert 1 (Ioc 1 (q - 1)) := by
      ext t
      simp only [mem_Ioo, mem_insert, mem_Ioc]
      omega
    rw [hset, sum_insert (by simp)]
    have h1 := sum_Ioc_inv_le_log (D := 1) (N := q - 1) one_pos (by omega)
    have h2 : Real.log ((q - 1 : ℕ) : ℝ) ≤ Real.log q :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < q - 1)) (by exact_mod_cast Nat.sub_le q 1)
    simp only [Nat.cast_one, div_one, Real.log_one, sub_zero] at h1 ⊢
    linarith

theorem sum_Ioo_inv_sub (q : ℕ) :
    ∑ t ∈ Ioo 0 q, (1 / ((q:ℝ) - t)) = ∑ t ∈ Ioo 0 q, (1 / t : ℝ) := by
  refine sum_nbij' (fun t => q - t) (fun t => q - t) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [mem_Ioo] at ht ⊢
    omega
  · intro t ht
    simp only [mem_Ioo] at ht ⊢
    omega
  · intro t ht
    simp only [mem_Ioo] at ht
    omega
  · intro t ht
    simp only [mem_Ioo] at ht
    omega
  · intro t ht
    simp only [mem_Ioo] at ht
    rw [Nat.cast_sub ht.2.le]

/-! ### Small divisors not divisible by `q` -/

/-- Distance from `α d` to the integers in terms of the residue of `a d` modulo `q`. -/
theorem residue_gap {α : ℝ} {r : ℚ} {Q d : ℕ}
    (hr : |α - r| ≤ 1 / (((Q:ℝ) + 1) * r.den)) (hd : 2 * d ≤ Q + 1) (hnd : ¬ r.den ∣ d)
    (k : ℤ) :
    min (resid r.num r.den d : ℝ) ((r.den : ℝ) - resid r.num r.den d) / (2 * r.den) ≤
      |α * d - k| := by
  set q := r.den with hqdef
  set a := r.num with hadef
  have hq : 0 < q := r.den_pos
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hcop : IsCoprime a (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact r.reduced
  set t := resid a q d with htdef
  have ht0 : 0 < t := Nat.pos_of_ne_zero (resid_ne_zero hq hcop hnd)
  have htq : t < q := resid_lt a hq d
  have ht0R : (1:ℝ) ≤ t := by exact_mod_cast ht0
  have htqR : (t:ℝ) + 1 ≤ q := by exact_mod_cast htq
  set m := min (t : ℝ) ((q : ℝ) - t) with hmdef
  have hm1 : 1 ≤ m := le_min ht0R (by linarith)
  -- integer identity `a d - k q = q j + t`
  have hdecomp : (a * d : ℤ) = q * ((a * d) / (q : ℤ)) + t := by
    rw [htdef, resid_cast a hq d]
    exact (Int.mul_ediv_add_emod _ _).symm
  set j : ℤ := (a * d) / (q : ℤ) - k with hjdef
  have hreal : (a : ℝ) * d - k * q = q * j + t := by
    have h : (a * d - k * q : ℤ) = q * j + t := by
      rw [hjdef]
      linear_combination hdecomp
    exact_mod_cast h
  have hkey : m ≤ |(a : ℝ) * d - k * q| := by
    rw [hreal]
    rcases le_or_gt 0 j with hj | hj
    · have hjR : (0:ℝ) ≤ j := by exact_mod_cast hj
      have : (t:ℝ) ≤ q * j + t := by nlinarith
      exact (min_le_left _ _).trans (this.trans (le_abs_self _))
    · have hjR : (j:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hj
      have : (q:ℝ) - t ≤ -(q * j + t) := by nlinarith
      exact (min_le_right _ _).trans (this.trans (neg_le_abs _))
  have hrat : (r : ℝ) * d - k = ((a : ℝ) * d - k * q) / q := by
    rw [Rat.cast_def, hqdef, hadef]
    field_simp
  have h2 : m / q ≤ |(r : ℝ) * d - k| := by
    rw [hrat, abs_div, abs_of_pos hqR]
    exact div_le_div_of_nonneg_right hkey hqR.le
  have h3 : |α - r| * d ≤ 1 / (2 * q) := by
    have hQ : (0:ℝ) < (Q:ℝ) + 1 := by positivity
    have hdR : 2 * (d:ℝ) ≤ Q + 1 := by exact_mod_cast hd
    calc |α - r| * d ≤ 1 / (((Q:ℝ) + 1) * q) * d :=
          mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg d)
      _ ≤ 1 / (2 * q) := by
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have h4 : |(r : ℝ) * d - k| ≤ |α - r| * d + |α * d - k| := by
    have : (r : ℝ) * d - k = -((α - r) * d) + (α * d - k) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, Nat.abs_cast]
  have h5 : m / (2 * q) ≤ m / q - 1 / (2 * q) := by
    have h : m / q - 1 / (2 * q) - m / (2 * q) = (m - 1) / (2 * q) := by
      field_simp
      ring
    have h' : 0 ≤ (m - 1) / (2 * (q:ℝ)) := div_nonneg (by linarith) (by positivity)
    linarith
  linarith

/-- Bound for one inner sum with `q ∤ d`. -/
theorem norm_innerI_le_of_not_dvd {α : ℝ} {r : ℚ} {Q d : ℕ} (N : ℕ)
    (hr : |α - r| ≤ 1 / (((Q:ℝ) + 1) * r.den)) (hd : 2 * d ≤ Q + 1) (hnd : ¬ r.den ∣ d) :
    ‖innerI α N d‖ ≤ Real.log N ^ 2 * (2 * r.den) *
      (1 / (resid r.num r.den d : ℝ) + 1 / ((r.den : ℝ) - resid r.num r.den d)) := by
  have hq : 0 < r.den := r.den_pos
  have hqR : (0:ℝ) < r.den := by exact_mod_cast hq
  have hcop : IsCoprime r.num (r.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact r.reduced
  set t := resid r.num r.den d with htdef
  have ht0 : 0 < t := Nat.pos_of_ne_zero (resid_ne_zero hq hcop hnd)
  have htq : t < r.den := resid_lt r.num hq d
  have ht0R : (0:ℝ) < t := by exact_mod_cast ht0
  have htqR : (0:ℝ) < (r.den : ℝ) - t := by
    have : (t:ℝ) < r.den := by exact_mod_cast htq
    linarith
  set m := min (t : ℝ) ((r.den : ℝ) - t) with hmdef
  have hm0 : 0 < m := lt_min ht0R htqR
  have hgap := residue_gap hr hd hnd (round (α * d))
  have hgap0 : 0 < |α * d - round (α * d)| := lt_of_lt_of_le (by positivity) hgap
  have hsum : innerI α N d =
      ∑ m ∈ Ioc 0 (N / d), ((Real.log m ^ 2 : ℝ) : ℂ) * phase (α * d * m) := by
    rw [innerI]
    refine sum_congr rfl fun m _ => ?_
    rw [Nat.cast_mul, mul_assoc]
  have hlog : Real.log ((N / d : ℕ) : ℝ) ^ 2 ≤ Real.log N ^ 2 := by
    rcases Nat.eq_zero_or_pos (N / d) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      positivity
    · exact pow_le_pow_left₀ (Real.log_natCast_nonneg _) (Real.log_le_log (by exact_mod_cast h0)
        (by exact_mod_cast Nat.div_le_self N d)) 2
  have hminv : 1 / m ≤ 1 / (t:ℝ) + 1 / ((r.den : ℝ) - t) := by
    rcases min_choice (t : ℝ) ((r.den : ℝ) - t) with h | h
    · rw [hmdef, h]
      have : 0 ≤ 1 / ((r.den : ℝ) - t) := by positivity
      linarith
    · rw [hmdef, h]
      have : 0 ≤ 1 / (t : ℝ) := by positivity
      linarith
  rw [hsum]
  calc ‖∑ m ∈ Ioc 0 (N / d), ((Real.log m ^ 2 : ℝ) : ℂ) * phase (α * d * m)‖
      ≤ Real.log ((N / d : ℕ) : ℝ) ^ 2 / |α * d - round (α * d)| :=
        norm_sum_log_sq_phase_le (α * d) (abs_pos.mp hgap0) (N / d)
    _ ≤ Real.log N ^ 2 / (m / (2 * r.den)) :=
        div_le_div₀ (sq_nonneg _) hlog (by positivity) hgap
    _ = Real.log N ^ 2 * (2 * r.den) * (1 / m) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hminv (by positivity)

/-- The divisors `d ≤ D` not divisible by the denominator. -/
theorem typeI_mid_le {α : ℝ} {r : ℚ} {Q D : ℕ} (N : ℕ)
    (hr : |α - r| ≤ 1 / (((Q:ℝ) + 1) * r.den)) (hD : 2 * D ≤ Q + 1) :
    ∑ d ∈ Ioc 0 D with ¬ r.den ∣ d, ‖innerI α N d‖ ≤
      4 * (D + r.den) * (1 + Real.log r.den) * Real.log N ^ 2 := by
  have hq : 0 < r.den := r.den_pos
  have hqR : (0:ℝ) < r.den := by exact_mod_cast hq
  have hcop : IsCoprime r.num (r.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact r.reduced
  let φ : ℕ → ℝ := fun t => if 0 < t ∧ t < r.den then 1 / (t:ℝ) + 1 / ((r.den : ℝ) - t) else 0
  have hφ : ∀ t, 0 ≤ φ t := by
    intro t
    simp only [φ]
    split_ifs with h
    · have h1 : (0:ℝ) < t := by exact_mod_cast h.1
      have h2 : (0:ℝ) < (r.den : ℝ) - t := by
        have : (t:ℝ) < r.den := by exact_mod_cast h.2
        linarith
      positivity
    · exact le_rfl
  have hlogN : 0 ≤ Real.log (N : ℝ) ^ 2 * (2 * r.den) := by positivity
  have hstep : ∑ d ∈ Ioc 0 D with ¬ r.den ∣ d, ‖innerI α N d‖ ≤
      ∑ d ∈ Ioc 0 D with ¬ r.den ∣ d,
        Real.log N ^ 2 * (2 * r.den) * φ (resid r.num r.den d) := by
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
    have hdD : 2 * d ≤ Q + 1 := (Nat.mul_le_mul_left 2 (mem_Ioc.mp hd1).2).trans hD
    have ht0 : 0 < resid r.num r.den d := Nat.pos_of_ne_zero (resid_ne_zero hq hcop hd2)
    have htq : resid r.num r.den d < r.den := resid_lt r.num hq d
    simp only [φ, if_pos (And.intro ht0 htq)]
    exact norm_innerI_le_of_not_dvd N hr hdD hd2
  have hφsum : ∑ t ∈ Ioo 0 r.den, φ t ≤ 2 * (1 + Real.log r.den) := by
    have : ∑ t ∈ Ioo 0 r.den, φ t =
        ∑ t ∈ Ioo 0 r.den, (1 / (t:ℝ) + 1 / ((r.den : ℝ) - t)) := by
      refine sum_congr rfl fun t ht => ?_
      simp only [φ, if_pos (mem_Ioo.mp ht)]
    rw [this, sum_add_distrib, sum_Ioo_inv_sub]
    linarith [sum_Ioo_inv_le r.den]
  have hφsum0 : 0 ≤ ∑ t ∈ Ioo 0 r.den, φ t := sum_nonneg fun t _ => hφ t
  have hcount : (r.den : ℝ) * ((D / r.den + 1 : ℕ) : ℝ) ≤ D + r.den := by
    have : r.den * (D / r.den + 1) ≤ D + r.den := by
      rw [mul_add, mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le D r.den) _
    exact_mod_cast this
  have hlog2 : 0 ≤ Real.log (N : ℝ) ^ 2 := sq_nonneg _
  have hlogq : 0 ≤ 1 + Real.log (r.den : ℝ) := by
    have := Real.log_natCast_nonneg r.den
    linarith
  calc ∑ d ∈ Ioc 0 D with ¬ r.den ∣ d, ‖innerI α N d‖
      ≤ Real.log N ^ 2 * (2 * r.den) *
          ∑ d ∈ Ioc 0 D with ¬ r.den ∣ d, φ (resid r.num r.den d) := by
        rw [mul_sum]
        exact hstep
    _ ≤ Real.log N ^ 2 * (2 * r.den) *
          (((D / r.den + 1 : ℕ) : ℝ) * ∑ t ∈ Ioo 0 r.den, φ t) :=
        mul_le_mul_of_nonneg_left (sum_resid_le hq hcop D φ hφ) hlogN
    _ = Real.log N ^ 2 * 2 * ((r.den : ℝ) * ((D / r.den + 1 : ℕ) : ℝ)) *
          ∑ t ∈ Ioo 0 r.den, φ t := by ring
    _ ≤ Real.log N ^ 2 * 2 * (D + r.den) * (2 * (1 + Real.log r.den)) := by
        apply mul_le_mul _ hφsum hφsum0 (by positivity)
        exact mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = 4 * (D + r.den) * (1 + Real.log r.den) * Real.log N ^ 2 := by ring

/-! ### Divisors divisible by `q` -/

theorem moebius_mul_eq (q e : ℕ) :
    ((μ (q * e) : ℤ) : ℝ) = ((μ q : ℤ) : ℝ) * moebiusCoprime q e := by
  rw [moebiusCoprime_apply]
  by_cases h : e.Coprime q
  · rw [if_pos h, isMultiplicative_moebius.map_mul_of_coprime h.symm, Int.cast_mul]
  · rw [if_neg h, mul_zero]
    have : ¬ Squarefree (q * e) := fun hsq => h (Nat.squarefree_mul_iff.mp hsq).1.symm
    rw [moebius_eq_zero_of_not_squarefree this, Int.cast_zero]

theorem logSq_eq : logSq = (ζ : ArithmeticFunction ℝ) * lambdaTwo := by
  rw [lambdaTwo, ← mul_assoc, coe_zeta_mul_coe_moebius, one_mul]

theorem moebiusCoprime_mul_logSq_nonneg (q k : ℕ) : 0 ≤ (moebiusCoprime q * logSq) k := by
  rw [logSq_eq, ← mul_assoc, mul_apply]
  exact sum_nonneg fun x _ => mul_nonneg (moebiusCoprime_mul_zeta_nonneg q _) (lambdaTwo_nonneg _)

/-- Positivity of `Λ₂` bounds the coprime truncation of `μ * log²`. -/
theorem sum_moebiusCoprime_mul_logSq_le {q : ℕ} (hq : 0 < q) (K : ℕ) :
    ∑ k ∈ Ioc 0 K, (moebiusCoprime q * logSq) k ≤
      (Real.log 4 + 4) * K * (2 * Real.log K + (Real.log 4 + 4)) * (2 * Real.log q + 1) := by
  have hc : 0 ≤ Real.log 4 + 4 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hlogK : 0 ≤ Real.log (K : ℝ) := Real.log_natCast_nonneg K
  rw [logSq_eq, ← mul_assoc, sum_Ioc_mul_eq_sum_sum]
  have hterm : ∀ e ∈ Ioc 0 K,
      (moebiusCoprime q * (ζ : ArithmeticFunction ℝ)) e * ∑ j ∈ Ioc 0 (K / e), lambdaTwo j ≤
        (Real.log 4 + 4) * K * (2 * Real.log K + (Real.log 4 + 4)) *
          (if e.primeFactors ⊆ q.primeFactors then (e:ℝ)⁻¹ else 0) := by
    intro e he
    have he0 : 0 < e := (mem_Ioc.mp he).1
    have heR : (0:ℝ) < e := by exact_mod_cast he0
    rw [moebiusCoprime_mul_zeta_apply q he0.ne']
    have hiff : (∀ p ∈ e.primeFactors, p ∣ q) ↔ e.primeFactors ⊆ q.primeFactors := by
      constructor
      · intro h p hp
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h p hp, hq.ne'⟩
      · intro h p hp
        exact Nat.dvd_of_mem_primeFactors (h hp)
    by_cases hcond : e.primeFactors ⊆ q.primeFactors
    · rw [if_pos (hiff.mpr hcond), if_pos hcond, one_mul]
      have hlog : Real.log ((K / e : ℕ) : ℝ) ≤ Real.log K := by
        rcases Nat.eq_zero_or_pos (K / e) with h0 | h0
        · rw [h0]
          simpa using hlogK
        · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast Nat.div_le_self K e)
      calc ∑ j ∈ Ioc 0 (K / e), lambdaTwo j
          ≤ (Real.log 4 + 4) * ((K / e : ℕ) : ℝ) *
              (2 * Real.log ((K / e : ℕ) : ℝ) + (Real.log 4 + 4)) := sum_lambdaTwo_le _
        _ ≤ (Real.log 4 + 4) * ((K:ℝ) / e) * (2 * Real.log K + (Real.log 4 + 4)) := by
            apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left Nat.cast_div_le hc
        _ = (Real.log 4 + 4) * K * (2 * Real.log K + (Real.log 4 + 4)) * (e:ℝ)⁻¹ := by
            rw [div_eq_mul_inv]
            ring
    · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond, zero_mul, mul_zero]
  calc _ ≤ ∑ e ∈ Ioc 0 K, (Real.log 4 + 4) * K * (2 * Real.log K + (Real.log 4 + 4)) *
          (if e.primeFactors ⊆ q.primeFactors then (e:ℝ)⁻¹ else 0) := sum_le_sum hterm
    _ = (Real.log 4 + 4) * K * (2 * Real.log K + (Real.log 4 + 4)) *
          ∑ e ∈ Ioc 0 K with e.primeFactors ⊆ q.primeFactors, (e:ℝ)⁻¹ := by
        rw [← mul_sum, sum_filter]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_primeFactors_subset_le q K hq) (by positivity)

/-- The divisors divisible by the denominator. -/
theorem typeI_major_le (α : ℝ) (N : ℕ) {q : ℕ} (hq : 0 < q) :
    ‖∑ d ∈ Ioc 0 N with q ∣ d, ((μ d : ℤ) : ℂ) * innerI α N d‖ ≤
      (Real.log 4 + 4) * ((N:ℝ) / q) * (2 * Real.log N + (Real.log 4 + 4)) *
        (2 * Real.log q + 1) := by
  have hc : 0 ≤ Real.log 4 + 4 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  let h : ℕ → ℂ := fun k => phase (α * ((q * k : ℕ) : ℝ))
  have h1 : ∑ d ∈ Ioc 0 N with q ∣ d, ((μ d : ℤ) : ℂ) * innerI α N d =
      ∑ e ∈ Ioc 0 (N / q), ((μ (q * e) : ℤ) : ℂ) * innerI α N (q * e) := by
    refine sum_nbij' (fun d => d / q) (fun e => q * e) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      obtain ⟨c, rfl⟩ := hd2
      have hd3 := mem_Ioc.mp hd1
      rw [Nat.mul_div_cancel_left c hq]
      refine mem_Ioc.mpr ⟨Nat.pos_of_ne_zero ?_, ?_⟩
      · rintro rfl
        simp at hd3
      · rw [Nat.le_div_iff_mul_le hq, mul_comm]
        exact hd3.2
    · intro e he
      obtain ⟨he1, he2⟩ := mem_Ioc.mp he
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hq he1, ?_⟩, dvd_mul_right q e⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hq).mp he2
    · intro d hd
      exact Nat.mul_div_cancel' (mem_filter.mp hd).2
    · intro e _
      exact Nat.mul_div_cancel_left e hq
    · intro d hd
      rw [Nat.mul_div_cancel' (mem_filter.mp hd).2]
  have h2 : ∑ e ∈ Ioc 0 (N / q), ((μ (q * e) : ℤ) : ℂ) * innerI α N (q * e) =
      ((μ q : ℤ) : ℂ) *
        ∑ k ∈ Ioc 0 (N / q), (((moebiusCoprime q * logSq) k : ℝ) : ℂ) * h k := by
    rw [sum_Ioc_mul_twist, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [innerI, ← Nat.div_div_eq_div_mul, mul_sum, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    have hcast : ((μ (q * e) : ℤ) : ℂ) =
        ((μ q : ℤ) : ℂ) * ((moebiusCoprime q e : ℝ) : ℂ) := by
      have := congrArg (fun x : ℝ => (x : ℂ)) (moebius_mul_eq q e)
      simpa using this
    simp only [h]
    rw [hcast, logSq_apply, mul_assoc q e m]
    ring
  rw [h1, h2, norm_mul]
  have hμ : ‖((μ q : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast abs_moebius_le_one
  have hsum : ‖∑ k ∈ Ioc 0 (N / q), (((moebiusCoprime q * logSq) k : ℝ) : ℂ) * h k‖ ≤
      ∑ k ∈ Ioc 0 (N / q), (moebiusCoprime q * logSq) k := by
    refine norm_sum_le_of_le _ fun k _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (moebiusCoprime_mul_logSq_nonneg q k)]
    simp only [h]
    rw [norm_phase, mul_one]
  have hK : ((N / q : ℕ) : ℝ) ≤ (N:ℝ) / q := Nat.cast_div_le
  have hlogK : Real.log ((N / q : ℕ) : ℝ) ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos (N / q) with h0 | h0
    · rw [h0]
      simpa using Real.log_natCast_nonneg N
    · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast Nat.div_le_self N q)
  have hlogq : 0 ≤ 2 * Real.log (q : ℝ) + 1 := by
    have := Real.log_natCast_nonneg q
    linarith
  have hlogK0 : 0 ≤ Real.log ((N / q : ℕ) : ℝ) := Real.log_natCast_nonneg _
  calc ‖((μ q : ℤ) : ℂ)‖ *
        ‖∑ k ∈ Ioc 0 (N / q), (((moebiusCoprime q * logSq) k : ℝ) : ℂ) * h k‖
      ≤ 1 * ∑ k ∈ Ioc 0 (N / q), (moebiusCoprime q * logSq) k :=
        mul_le_mul hμ hsum (norm_nonneg _) zero_le_one
    _ ≤ (Real.log 4 + 4) * ((N / q : ℕ) : ℝ) *
          (2 * Real.log ((N / q : ℕ) : ℝ) + (Real.log 4 + 4)) * (2 * Real.log q + 1) := by
        rw [one_mul]
        exact sum_moebiusCoprime_mul_logSq_le hq _
    _ ≤ (Real.log 4 + 4) * ((N:ℝ) / q) * (2 * Real.log N + (Real.log 4 + 4)) *
          (2 * Real.log q + 1) := by
        apply mul_le_mul_of_nonneg_right _ hlogq
        apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hK hc

/-! ### The combined Type I bound -/

/-- Explicit bound for the Type I sum near a reduced fraction. -/
theorem norm_typeISum_le {α : ℝ} {r : ℚ} {Q D N : ℕ}
    (hr : |α - r| ≤ 1 / (((Q:ℝ) + 1) * r.den)) (hD0 : 0 < D) (hDN : D ≤ N)
    (hD : 2 * D ≤ Q + 1) :
    ‖typeISum (fun m => phase (α * m)) N‖ ≤
      (Real.log 4 + 4) * ((N:ℝ) / r.den) * (2 * Real.log N + (Real.log 4 + 4)) *
          (2 * Real.log r.den + 1)
        + 4 * (D + r.den) * (1 + Real.log r.den) * Real.log N ^ 2
        + N * Real.log ((N:ℝ) / D) ^ 3 := by
  have hterm : ∀ d, ‖((μ d : ℤ) : ℂ) * innerI α N d‖ ≤ ‖innerI α N d‖ := by
    intro d
    rw [norm_mul]
    have hμ : ‖((μ d : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast abs_moebius_le_one
    exact mul_le_of_le_one_left (norm_nonneg _) hμ
  have hsplit : ∑ d ∈ Ioc 0 N with ¬ r.den ∣ d, ‖innerI α N d‖ ≤
      (∑ d ∈ Ioc 0 D with ¬ r.den ∣ d, ‖innerI α N d‖) + ∑ d ∈ Ioc D N, ‖innerI α N d‖ := by
    have hdisj : Disjoint ({d ∈ Ioc 0 D | ¬ r.den ∣ d}) ({d ∈ Ioc D N | ¬ r.den ∣ d}) := by
      rw [disjoint_left]
      intro d h1 h2
      have a1 := (mem_Ioc.mp (mem_filter.mp h1).1).2
      have a2 := (mem_Ioc.mp (mem_filter.mp h2).1).1
      omega
    rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le D) hDN, filter_union, sum_union hdisj]
    exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => norm_nonneg _)
  rw [typeISum_phase, ← sum_filter_add_sum_filter_not (Ioc 0 N) (fun d => r.den ∣ d)]
  calc _ ≤ ‖∑ d ∈ Ioc 0 N with r.den ∣ d, ((μ d : ℤ) : ℂ) * innerI α N d‖ +
        ‖∑ d ∈ Ioc 0 N with ¬ r.den ∣ d, ((μ d : ℤ) : ℂ) * innerI α N d‖ := norm_add_le _ _
    _ ≤ ‖∑ d ∈ Ioc 0 N with r.den ∣ d, ((μ d : ℤ) : ℂ) * innerI α N d‖ +
        ∑ d ∈ Ioc 0 N with ¬ r.den ∣ d, ‖innerI α N d‖ :=
        add_le_add le_rfl (norm_sum_le_of_le _ fun d _ => hterm d)
    _ ≤ _ := by
        have h1 := typeI_major_le α N r.den_pos
        have h2 := typeI_mid_le N hr hD
        have h3 := typeI_tail_le α hD0 hDN
        linarith

end DyadicSign.PrimeRotation
