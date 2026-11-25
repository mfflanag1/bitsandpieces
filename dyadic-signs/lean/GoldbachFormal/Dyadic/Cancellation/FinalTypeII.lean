import GoldbachFormal.Dyadic.Cancellation.FinalTypeI
import GoldbachFormal.Dyadic.Cancellation.TypeIISum

/-!
# The bilinear sum for large `N`

The grid starts at `M = ⌊exp √(log N)⌋`, the relative block length is `1/s` with
`s = ⌈K (1 + (log N)⁸ / q)⌉`, `K = 1032807 / ε`, and the sieve level is
`Z = ⌈(log N)⁸⌉ + 128 + 16 (2 s + 1)`. For `q ≤ (log N)⁴` the blocks are bounded
with Brun–Titchmarsh, otherwise with the trivial count of a residue class. In both
cases the bilinear sum is at most `(ε/2) N log N` once `log N` is large and
`q ≥ (645504 / ε)⁴`.
-/

open Finset

namespace DyadicSign.PrimeRotation

/-- The start of the grid. -/
noncomputable def gridStart (N : ℕ) : ℕ := ⌊Real.exp (√(Real.log N))⌋₊

theorem log_le_sqrt_sqrt_mul (q : ℕ) (hq : 0 < q) :
    2 * Real.log q + 1 ≤ 8 * √(√(q:ℝ)) := by
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hs1 : 1 ≤ √(q:ℝ) := Real.one_le_sqrt.mpr hqR
  have hy1 : 1 ≤ √(√(q:ℝ)) := Real.one_le_sqrt.mpr hs1
  have h1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hy1)
  rw [Real.log_sqrt (by linarith), Real.log_sqrt (by linarith)] at h1
  linarith

private theorem final_low {c N L lM ε sL : ℝ} (hc0 : 0 ≤ c) (hc6 : c ≤ 6) (hN : 0 ≤ N)
    (hsL0 : 0 ≤ sL) (hlM : lM ≤ sL) (hL : sL * sL = L) (h1 : 192 ≤ ε * sL)
    (h2 : 1152 ≤ ε * L) : 2 * (c * N * (lM + c)) ≤ ε / 8 * (N * L) := by
  have h3 : c * N * (lM + c) ≤ 6 * N * (sL + 6) := by
    have a : c * N ≤ 6 * N := mul_le_mul_of_nonneg_right hc6 hN
    have b : lM + c ≤ sL + 6 := by linarith only [hlM, hc6]
    have b1 : c * N * (lM + c) ≤ c * N * (sL + 6) :=
      mul_le_mul_of_nonneg_left b (mul_nonneg hc0 hN)
    have b2 : c * N * (sL + 6) ≤ 6 * N * (sL + 6) :=
      mul_le_mul_of_nonneg_right a (by linarith only [hsL0])
    linarith only [b1, b2]
  have h4 : 12 * sL ≤ ε / 16 * L := by
    have h5 : 0 ≤ (ε * sL - 192) * sL := mul_nonneg (by linarith only [h1]) hsL0
    rw [← hL]
    linarith only [h5]
  have h6 : 0 ≤ N * (ε / 8 * L - 12 * sL - 72) :=
    mul_nonneg hN (by linarith only [h4, h2])
  linarith only [h3, h6]

private theorem final_err {N L s q Q1 ε : ℝ} (hN : 0 ≤ N) (hL : 0 < L) (hs : 0 < s)
    (hq : 0 < q) (hQ1 : 0 < Q1) (hsK : 242064 ≤ ε * s)
    (hsq : 322752 * Real.pi * L ^ 8 ≤ ε * (s * q)) (hNQ : N ≤ Q1 * L ^ 8) :
    3 * s * L * (10086 * N / s ^ 2 + 13448 * Real.pi * (1 / (Q1 * q)) * N ^ 2 / s ^ 2) ≤
      ε / 4 * (N * L) := by
  have hNL : 0 ≤ N * L := mul_nonneg hN hL.le
  have e1 : 3 * s * L * (10086 * N / s ^ 2) = 30258 * (N * L) / s := by
    field_simp
    ring
  have e2 : 3 * s * L * (13448 * Real.pi * (1 / (Q1 * q)) * N ^ 2 / s ^ 2) =
      40344 * Real.pi * N * (N * L) / (s * (Q1 * q)) := by
    field_simp
    ring
  have b1 : 30258 * (N * L) / s ≤ ε / 8 * (N * L) := by
    rw [div_le_iff₀ hs]
    have h := mul_nonneg hNL (sub_nonneg.mpr hsK)
    linarith only [h]
  have b2 : 40344 * Real.pi * N * (N * L) / (s * (Q1 * q)) ≤ ε / 8 * (N * L) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 322752 * Real.pi * N ≤ ε * (s * q) * Q1 := by
      calc 322752 * Real.pi * N ≤ 322752 * Real.pi * (Q1 * L ^ 8) :=
            mul_le_mul_of_nonneg_left hNQ (by positivity)
        _ = (322752 * Real.pi * L ^ 8) * Q1 := by ring
        _ ≤ ε * (s * q) * Q1 := mul_le_mul_of_nonneg_right hsq hQ1.le
    have h := mul_nonneg hNL (sub_nonneg.mpr h1)
    linarith only [h]
  rw [mul_add, e1, e2]
  linarith only [b1, b2]

private theorem final_small {N L s y cq ε : ℝ} (hN : 0 ≤ N) (hL : 0 ≤ L) (hs : 0 < s)
    (hy : 0 < y) (hcq : cq ≤ 8 * y) (hεy : 645504 ≤ ε * y) :
    3 * s * L * (3362 * cq * N / (s * (y * y))) ≤ ε / 8 * (N * L) := by
  have hNL : 0 ≤ N * L := mul_nonneg hN hL
  have e : 3 * s * L * (3362 * cq * N / (s * (y * y))) = 10086 * cq * (N * L) / (y * y) := by
    field_simp
    ring
  rw [e, div_le_iff₀ (by positivity)]
  have h1 : 10086 * cq * (N * L) ≤ 10086 * (8 * y) * (N * L) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcq (by norm_num)) hNL
  have h2 := mul_nonneg (mul_nonneg hNL hy.le) (sub_nonneg.mpr hεy)
  linarith only [h1, h2]

private theorem final_large {N L s R ε : ℝ} (hN : 0 ≤ N) (hL : 0 < L) (hs : 0 < s)
    (hε : 0 < ε) (hR : R * L ^ 2 ≤ (ε / 984) ^ 2) :
    3 * s * L * (41 * L * (N / s) * √R) ≤ ε / 8 * (N * L) := by
  have hy : √R ≤ ε / (984 * L) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, le_div_iff₀ (by positivity)]
    calc R * (984 * L) ^ 2 = (R * L ^ 2) * 984 ^ 2 := by ring
      _ ≤ (ε / 984) ^ 2 * 984 ^ 2 := mul_le_mul_of_nonneg_right hR (by norm_num)
      _ = ε ^ 2 := by ring
  have e : 3 * s * L * (41 * L * (N / s) * √R) = 123 * (N * L) * (L * √R) := by
    field_simp
    ring
  have h1 : L * √R ≤ ε / 984 := by
    calc L * √R ≤ L * (ε / (984 * L)) := mul_le_mul_of_nonneg_left hy hL.le
      _ = ε / 984 := by field_simp
  rw [e]
  calc 123 * (N * L) * (L * √R) ≤ 123 * (N * L) * (ε / 984) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ε / 8 * (N * L) := by ring

/-- The bilinear sum is at most `(ε/2) N log N` in the admissible range. -/
theorem typeII_final {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {N : ℕ} (hL6 : 6 ≤ Real.log N)
    (hsqrt : 192 / ε ≤ √(Real.log N)) (hLε : 1152 / ε ≤ Real.log N)
    (hexp : 2 * (2 * (1032807 / ε) + 1) * (146 + 32 * (2 * (1032807 / ε) + 1)) ^ 8 *
      Real.log N ^ 72 ≤ Real.exp (√(Real.log N)))
    (hN18 : Real.log N ^ 18 ≤ N)
    (hL2 : (10 + 4 * (1032807 / ε)) * (984 / ε) ^ 2 ≤ Real.log N ^ 2)
    {α : ℝ} {r : ℚ} (hq0 : (645504 / ε) ^ 4 ≤ r.den) (hqQ : r.den ≤ cutoffQ N)
    (hr : |α - r| ≤ 1 / (((cutoffQ N : ℝ) + 1) * r.den)) :
    ‖typeIISum (fun m => phase (α * m)) N‖ ≤ ε / 2 * (N * Real.log N) := by
  generalize hLdef : Real.log (N:ℝ) = L at *
  generalize hKdef : (1032807:ℝ) / ε = K at *
  have hL1 : (1:ℝ) ≤ L := by linarith only [hL6]
  have hL0 : 0 < L := by linarith only [hL6]
  have hεK : ε * K = 1032807 := by
    rw [← hKdef]
    field_simp
  have hK : 1032807 ≤ K := by
    have h := mul_nonneg (sub_nonneg.mpr hε1) (show (0:ℝ) ≤ K by rw [← hKdef]; positivity)
    linarith only [h, hεK]
  have hK0 : 0 < K := by linarith only [hK]
  have hL8 : (1:ℝ) ≤ L ^ 8 := one_le_pow₀ hL1
  have hq : 0 < r.den := r.den_pos
  have hqR : (1:ℝ) ≤ r.den := by exact_mod_cast hq
  have hNpos : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN18
  have hNexp : Real.exp L = N := by rw [← hLdef, Real.exp_log hNpos]
  have h2N : 2 * L ^ 8 ≤ N := by
    have h10 : (2:ℝ) ≤ L ^ 10 := le_trans (by linarith only [hL6]) (le_self_pow₀ hL1 (by norm_num))
    have e : L ^ 18 = L ^ 10 * L ^ 8 := by ring
    have : 2 * L ^ 8 ≤ L ^ 10 * L ^ 8 := mul_le_mul_of_nonneg_right h10 (by positivity)
    linarith only [this, e, hN18]
  have hQle : (cutoffQ N : ℝ) ≤ N / L ^ 8 := by
    have h := cutoffQ_le (N := N) (by rw [hLdef]; exact hL1)
    rwa [hLdef] at h
  have hQlt : (N:ℝ) / L ^ 8 < cutoffQ N + 1 := by
    have h := lt_cutoffQ_add_one N
    rwa [hLdef] at h
  have hqNL : (r.den : ℝ) ≤ N / L ^ 8 := le_trans (by exact_mod_cast hqQ) hQle
  have hNQ : (N:ℝ) ≤ ((cutoffQ N : ℝ) + 1) * L ^ 8 := by
    have := (div_lt_iff₀ (by positivity : (0:ℝ) < L ^ 8)).mp hQlt
    linarith only [this]
  -- the block parameter `s`
  have hsarg0 : 0 ≤ K * (1 + L ^ 8 / r.den) := by positivity
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ, s = ⌈K * (1 + L ^ 8 / r.den)⌉₊ := ⟨_, rfl⟩
  have hsge : K * (1 + L ^ 8 / r.den) ≤ s := by rw [hsdef]; exact Nat.le_ceil _
  have hslt : (s:ℝ) < K * (1 + L ^ 8 / r.den) + 1 := by
    rw [hsdef]
    exact Nat.ceil_lt_add_one hsarg0
  have hfrac0 : 0 ≤ L ^ 8 / (r.den : ℝ) := by positivity
  have hsK : K ≤ s := by
    have : K ≤ K * (1 + L ^ 8 / r.den) :=
      le_mul_of_one_le_right hK0.le (by linarith only [hfrac0])
    linarith only [this, hsge]
  have hs2R : (2:ℝ) ≤ s := by linarith only [hsK, hK]
  have hs2 : 2 ≤ s := by exact_mod_cast hs2R
  have hs0 : (0:ℝ) < s := by linarith only [hs2R]
  have hsq : K * L ^ 8 ≤ s * r.den := by
    have h1 : K * (1 + L ^ 8 / r.den) * r.den ≤ s * r.den :=
      mul_le_mul_of_nonneg_right hsge (by linarith only [hqR])
    have e : K * (1 + L ^ 8 / r.den) * r.den = K * r.den + K * L ^ 8 := by
      field_simp
    have h2 : 0 ≤ K * (r.den : ℝ) := by positivity
    linarith only [h1, e, h2]
  have hsqlt : (s:ℝ) * r.den ≤ (K + 1) * r.den + K * L ^ 8 := by
    have h1 : (s:ℝ) * r.den ≤ (K * (1 + L ^ 8 / r.den) + 1) * r.den :=
      mul_le_mul_of_nonneg_right hslt.le (by linarith only [hqR])
    have e : (K * (1 + L ^ 8 / r.den) + 1) * r.den = (K + 1) * r.den + K * L ^ 8 := by
      field_simp
      ring
    linarith only [h1, e]
  have hsK₁ : (s:ℝ) ≤ (2 * K + 1) * L ^ 8 := by
    have h1 : L ^ 8 / (r.den : ℝ) ≤ L ^ 8 := div_le_self (by positivity) hqR
    have h2 : K * (1 + L ^ 8 / r.den) ≤ K * (1 + L ^ 8) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1]) hK0.le
    have h3 : K ≤ K * L ^ 8 := le_mul_of_one_le_right hK0.le hL8
    linarith only [hslt, h2, h3, hL8]
  -- the sieve level `Z`
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℕ, Z = ⌈L ^ 8⌉₊ + 128 + 16 * (2 * s + 1) := ⟨_, rfl⟩
  have hZ128 : 128 ≤ Z := by omega
  have hZs : 16 * (2 * s + 1) ≤ Z := by omega
  have hZR : (Z:ℝ) ≤ (146 + 32 * (2 * K + 1)) * L ^ 8 := by
    have hceil : ((⌈L ^ 8⌉₊ : ℕ) : ℝ) < L ^ 8 + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [hZdef]
    push_cast
    linarith only [hceil, hsK₁, hL8]
  -- the start of the grid
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = gridStart N := ⟨_, rfl⟩
  have hMle : (M:ℝ) ≤ Real.exp (√L) := by
    rw [hMdef, gridStart, hLdef]
    exact Nat.floor_le (by positivity)
  have hMlt : Real.exp (√L) < M + 1 := by
    rw [hMdef, gridStart, hLdef]
    exact Nat.lt_floor_add_one _
  have hprod : (((2 * s * Z ^ 8 : ℕ)) : ℝ) ≤ Real.exp (√L) := by
    push_cast
    calc 2 * (s:ℝ) * (Z:ℝ) ^ 8
        ≤ 2 * ((2 * K + 1) * L ^ 8) * ((146 + 32 * (2 * K + 1)) * L ^ 8) ^ 8 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsK₁ (by norm_num))
            (pow_le_pow_left₀ (Nat.cast_nonneg Z) hZR 8) (by positivity) (by positivity)
      _ = 2 * (2 * K + 1) * (146 + 32 * (2 * K + 1)) ^ 8 * L ^ 72 := by ring
      _ ≤ Real.exp (√L) := hexp
  have hM : 2 * s * Z ^ 8 ≤ M := by
    rw [hMdef, gridStart, hLdef]
    exact Nat.le_floor hprod
  have hM1 : 1 ≤ M := by
    have h1 : 1 ≤ 2 * s * Z ^ 8 := by
      have : 0 < Z ^ 8 := Nat.pow_pos (by omega)
      have h2 : 0 < 2 * s := by omega
      exact Nat.mul_pos h2 this
    exact h1.trans hM
  have hM0R : (0:ℝ) < M := by exact_mod_cast hM1
  have hsqrtL : √L ≤ L := by
    rw [Real.sqrt_le_iff]
    exact ⟨hL0.le, by nlinarith only [hL1]⟩
  have hMN : M ≤ N := by
    have : (M:ℝ) ≤ N := by
      rw [← hNexp]
      exact hMle.trans (Real.exp_le_exp.mpr hsqrtL)
    exact_mod_cast this
  have hlogM : Real.log (M:ℝ) ≤ √L := (Real.log_le_iff_le_exp hM0R).mpr hMle
  have hsqrt0 : 0 ≤ √L := Real.sqrt_nonneg L
  have hsqrtsq : √L * √L = L := Real.mul_self_sqrt hL0.le
  -- common pieces of the final bound
  have hc6 := log_four_add_four_le
  have hc0 : 0 ≤ Real.log 4 + 4 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith only [this]
  have hlow : 2 * ((Real.log 4 + 4) * N * (Real.log M + (Real.log 4 + 4))) ≤ ε / 8 * (N * L) :=
    final_low hc0 hc6 hNpos.le hsqrt0 hlogM hsqrtsq
      (by have := (div_le_iff₀ hε).mp hsqrt; linarith only [this])
      (by have := (div_le_iff₀ hε).mp hLε; linarith only [this])
  have hQ1 : (0:ℝ) < (cutoffQ N : ℝ) + 1 := by positivity
  have hpi := Real.pi_lt_d2
  have herr : 3 * s * L * (10086 * N / (s:ℝ) ^ 2 +
      13448 * Real.pi * (1 / (((cutoffQ N : ℝ) + 1) * r.den)) * (N:ℝ) ^ 2 / (s:ℝ) ^ 2) ≤
        ε / 4 * (N * L) := by
    refine final_err hNpos.le hL0 hs0 (by linarith only [hqR]) hQ1 ?_ ?_ hNQ
    · have := mul_le_mul_of_nonneg_left hsK hε.le
      linarith only [this, hεK]
    · have h1 : ε * (K * L ^ 8) ≤ ε * (s * r.den) := mul_le_mul_of_nonneg_left hsq hε.le
      have h2 : ε * (K * L ^ 8) = 1032807 * L ^ 8 := by
        rw [← mul_assoc, hεK]
      have h3 : 322752 * Real.pi * L ^ 8 ≤ 1032807 * L ^ 8 :=
        mul_le_mul_of_nonneg_right (by linarith only [hpi]) (by positivity)
      linarith only [h1, h2, h3]
  have hcount : 2 * (s:ℝ) * L + 1 ≤ 3 * s * L := by
    have : 1 ≤ (s:ℝ) * L := by nlinarith only [hs2R, hL1]
    linarith only [this]
  -- the two regimes
  have hfinal : ∃ B : ℝ, 0 ≤ B ∧
      (∀ A, M ≤ A → A * M ≤ N → BlockData N s A Z →
        ‖∑ m ∈ Ioc A (A + (A / s + 1)), rowII α N m‖ ≤ B) ∧
      3 * s * L * B ≤ 3 * ε / 8 * (N * L) := by
    by_cases hreg : (r.den : ℝ) ≤ L ^ 4
    · -- small denominators
      have hZq : r.den ^ 2 ≤ Z := by
        have h1 : ((r.den ^ 2 : ℕ) : ℝ) ≤ L ^ 8 := by
          push_cast
          calc (r.den : ℝ) ^ 2 ≤ (L ^ 4) ^ 2 := pow_le_pow_left₀ (by linarith only [hqR]) hreg 2
            _ = L ^ 8 := by ring
        have h2 : r.den ^ 2 ≤ ⌈L ^ 8⌉₊ := by
          have : ((r.den ^ 2 : ℕ) : ℝ) ≤ ((⌈L ^ 8⌉₊ : ℕ) : ℝ) := h1.trans (Nat.le_ceil _)
          exact_mod_cast this
        omega
      refine ⟨3362 * (2 * Real.log r.den + 1) * N / (s * √(r.den : ℝ))
        + 10086 * N / (s:ℝ) ^ 2 +
        13448 * Real.pi * (1 / (((cutoffQ N : ℝ) + 1) * r.den)) * (N:ℝ) ^ 2 / (s:ℝ) ^ 2,
        by positivity, fun A _ _ b => norm_block_small_le b hr hZq, ?_⟩
      have hy1 : 1 ≤ √(√(r.den : ℝ)) :=
        Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hqR)
      have hy0 : 0 < √(√(r.den : ℝ)) := lt_of_lt_of_le one_pos hy1
      have hyy : √(r.den : ℝ) = √(√(r.den : ℝ)) * √(√(r.den : ℝ)) :=
        (Real.mul_self_sqrt (Real.sqrt_nonneg _)).symm
      have hεy : 645504 ≤ ε * √(√(r.den : ℝ)) := by
        have h1 : 645504 / ε ≤ √(√(r.den : ℝ)) := by
          rw [Real.le_sqrt' (by positivity), Real.le_sqrt' (by positivity)]
          have e : ((645504 / ε) ^ 2) ^ 2 = (645504 / ε) ^ 4 := by ring
          rw [e]
          exact hq0
        have := (div_le_iff₀ hε).mp h1
        linarith only [this]
      have hmain := final_small (N := N) (L := L) (s := s) hNpos.le hL0.le hs0 hy0
        (log_le_sqrt_sqrt_mul r.den hq) hεy
      rw [← hyy] at hmain
      have hexpand : 3 * s * L * (3362 * (2 * Real.log r.den + 1) * N / (s * √(r.den : ℝ))
          + 10086 * N / (s:ℝ) ^ 2 +
          13448 * Real.pi * (1 / (((cutoffQ N : ℝ) + 1) * r.den)) * (N:ℝ) ^ 2 / (s:ℝ) ^ 2) =
          3 * s * L * (3362 * (2 * Real.log r.den + 1) * N / (s * √(r.den : ℝ))) +
          3 * s * L * (10086 * N / (s:ℝ) ^ 2 +
            13448 * Real.pi * (1 / (((cutoffQ N : ℝ) + 1) * r.den)) * (N:ℝ) ^ 2 / (s:ℝ) ^ 2) := by
        ring
      rw [hexpand]
      linarith only [hmain, herr]
    · -- large denominators
      have hreg' : L ^ 4 < (r.den : ℝ) := lt_of_not_ge hreg
      set R := 4 / (r.den : ℝ) + 4 * s / M + 2 * s * r.den / N with hRdef
      refine ⟨41 * L * (N / s) * √R + 10086 * N / (s:ℝ) ^ 2 +
        13448 * Real.pi * (1 / (((cutoffQ N : ℝ) + 1) * r.den)) * (N:ℝ) ^ 2 / (s:ℝ) ^ 2,
        by positivity,
        fun A hMA hAM b => by
          have h := norm_block_large_le b hr hM1 hMA hAM
          rwa [hLdef] at h, ?_⟩
      have hL4 : (0:ℝ) < L ^ 4 := by positivity
      have hL2pos : (0:ℝ) < L ^ 2 := by positivity
      -- first term of `R`
      have hR1 : 4 / (r.den : ℝ) * L ^ 2 ≤ 4 / L ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith only [hqR]) hL2pos]
        have e : 4 * L ^ 2 * L ^ 2 = 4 * L ^ 4 := by ring
        rw [e]
        linarith only [hreg']
      -- second term of `R`
      have hMbig : (2 * K + 1) * L ^ 12 ≤ M := by
        have hK₂ : (1:ℝ) ≤ (146 + 32 * (2 * K + 1)) ^ 8 :=
          one_le_pow₀ (by linarith only [hK0])
        have hL60 : L ^ 12 ≤ L ^ 72 := pow_le_pow_right₀ hL1 (by norm_num)
        have h1 : (2 * K + 1) * L ^ 12 ≤ (2 * K + 1) * (146 + 32 * (2 * K + 1)) ^ 8 * L ^ 72 := by
          calc (2 * K + 1) * L ^ 12 ≤ (2 * K + 1) * L ^ 72 :=
                mul_le_mul_of_nonneg_left hL60 (by linarith only [hK0])
            _ = (2 * K + 1) * 1 * L ^ 72 := by ring
            _ ≤ (2 * K + 1) * (146 + 32 * (2 * K + 1)) ^ 8 * L ^ 72 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK₂
                  (by linarith only [hK0])) (by positivity)
        have h2 : 1 ≤ (2 * K + 1) * (146 + 32 * (2 * K + 1)) ^ 8 * L ^ 72 := by
          have : (1:ℝ) ≤ L ^ 12 := one_le_pow₀ hL1
          have h3 : (1:ℝ) ≤ (2 * K + 1) * L ^ 12 := by nlinarith only [this, hK0]
          linarith only [h1, h3]
        linarith only [h1, h2, hexp, hMlt]
      have hR2 : 4 * (s:ℝ) / M * L ^ 2 ≤ 4 / L ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hM0R hL2pos]
        have h1 : 4 * (s:ℝ) * L ^ 2 * L ^ 2 ≤ 4 * ((2 * K + 1) * L ^ 8) * L ^ 2 * L ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsK₁ (by norm_num)) (by positivity)) (by positivity)
        have e : 4 * ((2 * K + 1) * L ^ 8) * L ^ 2 * L ^ 2 = 4 * ((2 * K + 1) * L ^ 12) := by ring
        linarith only [h1, e, hMbig]
      -- third term of `R`
      have hR3 : 2 * (s:ℝ) * r.den / N * L ^ 2 ≤ (4 * K + 2) / L ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hNpos hL2pos]
        have hq8 : (r.den : ℝ) * L ^ 8 ≤ N := (le_div_iff₀ (by positivity)).mp hqNL
        have h1 : (s:ℝ) * r.den * L ^ 4 ≤ (2 * K + 1) * N := by
          have a1 : (K + 1) * (r.den : ℝ) * L ^ 4 ≤ (K + 1) * N := by
            have : (r.den : ℝ) * L ^ 4 ≤ (r.den : ℝ) * L ^ 8 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by norm_num))
                (by linarith only [hqR])
            have h5 : (K + 1) * ((r.den : ℝ) * L ^ 4) ≤ (K + 1) * N :=
              mul_le_mul_of_nonneg_left (by linarith only [this, hq8]) (by linarith only [hK0])
            linarith only [h5]
          have a2 : K * L ^ 8 * L ^ 4 ≤ K * N := by
            have : L ^ 8 * L ^ 4 ≤ L ^ 18 := by
              have e : L ^ 8 * L ^ 4 = L ^ 12 := by ring
              rw [e]
              exact pow_le_pow_right₀ hL1 (by norm_num)
            have h5 : K * (L ^ 8 * L ^ 4) ≤ K * N :=
              mul_le_mul_of_nonneg_left (by linarith only [this, hN18]) hK0.le
            linarith only [h5]
          have a3 : (s:ℝ) * r.den * L ^ 4 ≤ ((K + 1) * r.den + K * L ^ 8) * L ^ 4 :=
            mul_le_mul_of_nonneg_right hsqlt (by positivity)
          linarith only [a1, a2, a3]
        have e : 2 * (s:ℝ) * r.den * L ^ 2 * L ^ 2 = 2 * (s * r.den * L ^ 4) := by ring
        rw [e]
        linarith only [h1]
      have hRL : R * L ^ 2 ≤ (ε / 984) ^ 2 := by
        have hsum : R * L ^ 2 ≤ (10 + 4 * K) / L ^ 2 := by
          have e : R * L ^ 2 = 4 / (r.den : ℝ) * L ^ 2 + 4 * (s:ℝ) / M * L ^ 2 +
              2 * (s:ℝ) * r.den / N * L ^ 2 := by
            rw [hRdef]
            ring
          have e2 : (10 + 4 * K) / L ^ 2 = 4 / L ^ 2 + 4 / L ^ 2 + (4 * K + 2) / L ^ 2 := by
            ring
          rw [e, e2]
          linarith only [hR1, hR2, hR3]
        refine hsum.trans ?_
        rw [div_le_iff₀ hL2pos]
        have h984 : (984 / ε) ^ 2 * (ε / 984) ^ 2 = 1 := by
          field_simp
        have h1 : (10 + 4 * K) * ((984 / ε) ^ 2 * (ε / 984) ^ 2) ≤ L ^ 2 * (ε / 984) ^ 2 := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hL2 (by positivity)
        rw [h984, mul_one] at h1
        linarith only [h1]
      have hmain := final_large (N := N) (L := L) (s := s) hNpos.le hL0 hs0 hε hRL
      have hexpand : 3 * s * L * (41 * L * (N / s) * √R + 10086 * N / (s:ℝ) ^ 2 +
          13448 * Real.pi * (1 / (((cutoffQ N : ℝ) + 1) * r.den)) * (N:ℝ) ^ 2 / (s:ℝ) ^ 2) =
          3 * s * L * (41 * L * (N / s) * √R) +
          3 * s * L * (10086 * N / (s:ℝ) ^ 2 +
            13448 * Real.pi * (1 / (((cutoffQ N : ℝ) + 1) * r.den)) * (N:ℝ) ^ 2 / (s:ℝ) ^ 2) := by
        ring
      rw [hexpand]
      linarith only [hmain, herr]
  obtain ⟨B, hB0, hblock, hBfin⟩ := hfinal
  have hbase := norm_typeIISum_le_of_blocks hs2 hZ128 hZs hM hMN B hB0 hblock
  rw [hLdef] at hbase
  have hcB : (2 * (s:ℝ) * L + 1) * B ≤ 3 * s * L * B := mul_le_mul_of_nonneg_right hcount hB0
  linarith only [hbase, hlow, hcB, hBfin]

end DyadicSign.PrimeRotation
