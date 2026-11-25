import GoldbachFormal.Dyadic.Cancellation.TypeI

/-!
# The Type I sum for large `N`

With the cutoff `Q = ⌊N / (log N)⁸⌋` and `D = ⌊(Q+1)/2⌋`, the explicit bound of
`norm_typeISum_le` is at most `(ε/2) N log N` once `log N` is large and the
denominator exceeds `(324/ε)²`.
-/

open Finset

namespace DyadicSign.PrimeRotation

/-- The cutoff for the rational approximation. -/
noncomputable def cutoffQ (N : ℕ) : ℕ := ⌊(N:ℝ) / Real.log N ^ 8⌋₊

theorem log_four_add_four_le : Real.log 4 + 4 ≤ 6 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have := Real.log_two_lt_d9
  linarith

theorem cutoffQ_le {N : ℕ} (hL : 1 ≤ Real.log N) : (cutoffQ N : ℝ) ≤ N / Real.log N ^ 8 :=
  Nat.floor_le (by positivity)

theorem lt_cutoffQ_add_one (N : ℕ) : (N:ℝ) / Real.log N ^ 8 < cutoffQ N + 1 :=
  Nat.lt_floor_add_one _

theorem one_le_cutoffQ {N : ℕ} (hL : 1 ≤ Real.log N) (hN : 2 * Real.log N ^ 8 ≤ N) :
    1 ≤ cutoffQ N := by
  apply Nat.le_floor
  rw [Nat.cast_one, le_div_iff₀ (by positivity)]
  have : (0:ℝ) ≤ Real.log N ^ 8 := by positivity
  linarith

theorem log_le_sqrt_mul (q : ℕ) (hq : 0 < q) : 2 * Real.log q + 1 ≤ 4 * √(q:ℝ) := by
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hs1 : 1 ≤ √(q:ℝ) := Real.one_le_sqrt.mpr hqR
  have hs0 : 0 < √(q:ℝ) := by linarith
  have h1 := Real.log_le_sub_one_of_pos hs0
  rw [Real.log_sqrt (by linarith)] at h1
  linarith

/-- The Type I sum is at most `(ε/2) N log N` in the admissible range. -/
theorem typeI_final {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hL6 : 6 ≤ Real.log N)
    (h2 : 96 ≤ ε * Real.log N ^ 6)
    (h3 : Real.log (Real.log N) ^ 3 ≤ ε / 4374 * Real.log N)
    (hN : 2 * Real.log N ^ 8 ≤ N) {α : ℝ} {r : ℚ} (hq0 : (432 / ε) ^ 2 ≤ r.den)
    (hqQ : r.den ≤ cutoffQ N)
    (hr : |α - r| ≤ 1 / (((cutoffQ N : ℝ) + 1) * r.den)) :
    ‖typeISum (fun m => phase (α * m)) N‖ ≤ ε / 2 * (N * Real.log N) := by
  set L := Real.log (N:ℝ) with hLdef
  set Q := cutoffQ N with hQdef
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hQ1 : 1 ≤ Q := one_le_cutoffQ hL1 hN
  have hQle : (Q:ℝ) ≤ N / L ^ 8 := cutoffQ_le hL1
  have hQlt : (N:ℝ) / L ^ 8 < Q + 1 := lt_cutoffQ_add_one N
  have hL8 : (1:ℝ) ≤ L ^ 8 := one_le_pow₀ hL1
  have hNpos : (0:ℝ) < N := by linarith
  have hNR : (N:ℝ) / L ^ 8 ≤ N := div_le_self hNpos.le hL8
  have hQN : Q ≤ N := by
    have : (Q:ℝ) ≤ N := hQle.trans hNR
    exact_mod_cast this
  have hq : 0 < r.den := r.den_pos
  have hqR : (1:ℝ) ≤ r.den := by exact_mod_cast hq
  have hqN : (r.den : ℝ) ≤ N := by exact_mod_cast hqQ.trans hQN
  have hlogq0 : 0 ≤ Real.log (r.den : ℝ) := Real.log_natCast_nonneg _
  have hlogq : Real.log (r.den : ℝ) ≤ L := Real.log_le_log (by linarith) hqN
  set D := (Q + 1) / 2 with hDdef
  have hD0 : 0 < D := by omega
  have hD2 : 2 * D ≤ Q + 1 := Nat.mul_div_le (Q + 1) 2
  have hDQ : D ≤ Q := by omega
  have hDN : D ≤ N := hDQ.trans hQN
  have hbound := norm_typeISum_le hr hD0 hDN hD2
  have hc := log_four_add_four_le
  have hc0 : 0 ≤ Real.log 4 + 4 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hNL : 0 ≤ (N:ℝ) * L := by positivity
  -- first term
  have hsq : 432 / ε ≤ √(r.den : ℝ) := by
    have h := Real.sqrt_le_sqrt hq0
    rwa [Real.sqrt_sq (by positivity)] at h
  have hsq0 : 0 < √(r.den : ℝ) := lt_of_lt_of_le (by positivity) hsq
  have ht1 : (Real.log 4 + 4) * ((N:ℝ) / r.den) * (2 * L + (Real.log 4 + 4)) *
      (2 * Real.log r.den + 1) ≤ ε / 6 * (N * L) := by
    have hd : 2 * Real.log r.den + 1 ≤ 4 * √(r.den : ℝ) := log_le_sqrt_mul _ hq
    obtain ⟨t, ht0, htq, ht432⟩ : ∃ t : ℝ, 0 < t ∧ (r.den : ℝ) = t * t ∧ 432 ≤ ε * t :=
      ⟨√(r.den : ℝ), hsq0, (Real.mul_self_sqrt (by linarith only [hqR])).symm, by
        have := (div_le_iff₀ hε).mp hsq
        linarith only [this]⟩
    have hd' : 2 * Real.log r.den + 1 ≤ 4 * t := by
      have e : √(r.den : ℝ) = t := by rw [htq, Real.sqrt_mul_self ht0.le]
      rwa [e] at hd
    have ha : (Real.log 4 + 4) * ((N:ℝ) / r.den) ≤ 6 * ((N:ℝ) / r.den) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    have hb : 2 * L + (Real.log 4 + 4) ≤ 3 * L := by linarith only [hc, hL6]
    have hprod : (Real.log 4 + 4) * ((N:ℝ) / r.den) * (2 * L + (Real.log 4 + 4)) *
        (2 * Real.log r.den + 1) ≤ 6 * ((N:ℝ) / r.den) * (3 * L) * (4 * t) :=
      mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity)) hd' (by positivity)
        (by positivity)
    have he : 6 * ((N:ℝ) / r.den) * (3 * L) * (4 * t) = 72 * (N * L) / t := by
      rw [htq]
      field_simp
      ring
    have hf : 72 * ((N:ℝ) * L) / t ≤ ε / 6 * (N * L) := by
      rw [div_le_iff₀ ht0]
      have h5 := mul_nonneg hNL (sub_nonneg.mpr ht432)
      linarith only [h5]
    linarith only [hprod, he, hf]
  -- second term
  have ht2 : 4 * ((D:ℝ) + r.den) * (1 + Real.log r.den) * L ^ 2 ≤ ε / 6 * (N * L) := by
    have ha : (D:ℝ) + r.den ≤ 2 * (N / L ^ 8) := by
      have h1 : (D:ℝ) ≤ Q := by exact_mod_cast hDQ
      have h2' : (r.den : ℝ) ≤ Q := by exact_mod_cast hqQ
      linarith
    have hb : 1 + Real.log r.den ≤ 2 * L := by linarith
    have hprod : 4 * ((D:ℝ) + r.den) * (1 + Real.log r.den) * L ^ 2 ≤
        4 * (2 * (N / L ^ 8)) * (2 * L) * L ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hb
        (by linarith) (by positivity)) (by positivity)
    have he : 4 * (2 * ((N:ℝ) / L ^ 8)) * (2 * L) * L ^ 2 = 16 * N / L ^ 5 := by
      field_simp
      norm_num
    have hf : 16 * (N:ℝ) / L ^ 5 ≤ ε / 6 * (N * L) := by
      rw [div_le_iff₀ (by positivity)]
      have e : ε / 6 * (N * L) * L ^ 5 = (ε * L ^ 6) * N / 6 := by ring
      rw [e]
      have h5 := mul_nonneg (sub_nonneg.mpr h2) hNpos.le
      linarith only [h5]
    linarith only [hprod, he, hf]
  -- third term
  have ht3 : (N:ℝ) * Real.log ((N:ℝ) / D) ^ 3 ≤ ε / 6 * (N * L) := by
    have hDR : (N:ℝ) / (4 * L ^ 8) ≤ D := by
      have h1 : (Q:ℝ) + 1 ≤ 2 * D + 1 := by
        have : Q + 1 ≤ 2 * D + 1 := by omega
        exact_mod_cast this
      have h2' : 2 ≤ (N:ℝ) / L ^ 8 := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h3' : (N:ℝ) / (4 * L ^ 8) = ((N:ℝ) / L ^ 8) / 4 := by
        field_simp
      linarith
    have hDpos : (0:ℝ) < D := by exact_mod_cast hD0
    have hratio : (N:ℝ) / D ≤ 4 * L ^ 8 := by
      rw [div_le_iff₀ hDpos]
      have := (div_le_iff₀ (by positivity : (0:ℝ) < 4 * L ^ 8)).mp hDR
      linarith
    have hratio1 : 1 ≤ (N:ℝ) / D := by
      rw [le_div_iff₀ hDpos, one_mul]
      exact_mod_cast hDN
    have hlog0 : 0 ≤ Real.log ((N:ℝ) / D) := Real.log_nonneg hratio1
    have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
    have hlog4 : Real.log 4 ≤ Real.log L := Real.log_le_log (by norm_num) (by linarith)
    have hlog : Real.log ((N:ℝ) / D) ≤ 9 * Real.log L := by
      have h1 := Real.log_le_log (by linarith) hratio
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
      push_cast at h1
      linarith
    have hcube : Real.log ((N:ℝ) / D) ^ 3 ≤ (9 * Real.log L) ^ 3 :=
      pow_le_pow_left₀ hlog0 hlog 3
    have h729 : (9 * Real.log L) ^ 3 = 729 * Real.log L ^ 3 := by ring
    have hfin : 729 * Real.log L ^ 3 ≤ ε / 6 * L := by linarith
    calc (N:ℝ) * Real.log ((N:ℝ) / D) ^ 3 ≤ N * (ε / 6 * L) :=
          mul_le_mul_of_nonneg_left (by linarith) hNpos.le
      _ = ε / 6 * (N * L) := by ring
  linarith

end DyadicSign.PrimeRotation
