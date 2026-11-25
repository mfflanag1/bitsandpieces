import GoldbachFormal.Dyadic.Cancellation.BlockBounds

/-!
# The bilinear sum over all blocks

With the rows `m ≤ M` and `m > N / M` discarded trivially, the remaining range is
covered by at most `2 s log N + 1` admissible blocks. A uniform bound for a single
block therefore bounds the whole bilinear sum.
-/

open Finset
open ArithmeticFunction hiding log

namespace DyadicSign.PrimeRotation

/-- Reduction of the bilinear sum to a uniform bound for admissible blocks. -/
theorem norm_typeIISum_le_of_blocks {α : ℝ} {N M s Z : ℕ} (hs : 2 ≤ s) (hZ128 : 128 ≤ Z)
    (hZs : 16 * (2 * s + 1) ≤ Z) (hM : 2 * s * Z ^ 8 ≤ M) (hMN : M ≤ N) (B : ℝ) (hB : 0 ≤ B)
    (hblock : ∀ A, M ≤ A → A * M ≤ N → BlockData N s A Z →
      ‖∑ m ∈ Ioc A (A + (A / s + 1)), rowII α N m‖ ≤ B) :
    ‖typeIISum (fun m => phase (α * m)) N‖ ≤
      2 * ((Real.log 4 + 4) * N * (Real.log M + (Real.log 4 + 4))) +
        (2 * s * Real.log N + 1) * B := by
  have hs0 : 0 < s := by omega
  have hZ8 : 0 < Z ^ 8 := Nat.pow_pos (by omega)
  have hsZ : 2 ≤ s * Z ^ 8 := (Nat.le_mul_of_pos_right s hZ8).trans' hs
  have hM2 : 2 ≤ M := by
    have : s * Z ^ 8 ≤ 2 * s * Z ^ 8 := by
      rw [mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have hM0 : 0 < M := by omega
  have hN2 : 2 ≤ N := hM2.trans hMN
  set T := N / M + 1 with hT
  set J := blockCount M s T with hJ
  set E := grid M s J with hE
  have hTE : T ≤ E := le_grid_blockCount M s T
  have hME : M ≤ E := by
    have := le_grid M s J
    omega
  rw [typeIISum_phase]
  have hsplit := norm_sum_rowII_split α (N := N) hME
  have hlow := sum_norm_rowII_low_le α N M
  have hhigh : ∑ m ∈ Ioc E N, ‖rowII α N m‖ ≤
      (Real.log 4 + 4) * N * (Real.log M + (Real.log 4 + 4)) := by
    refine (sum_norm_rowII_high_le α N E).trans ?_
    have hc : 0 ≤ (Real.log 4 + 4) * (N:ℝ) := by
      have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      positivity
    refine mul_le_mul_of_nonneg_left ?_ hc
    have hlt : N / (E + 1) < M := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have h1 : N < M * (N / M + 1) := Nat.lt_mul_div_succ N hM0
      have h2 : M * (N / M + 1) ≤ M * (E + 1) := Nat.mul_le_mul_left M (by omega)
      omega
    have hlog : Real.log ((N / (E + 1) : ℕ) : ℝ) ≤ Real.log M := by
      rcases Nat.eq_zero_or_pos (N / (E + 1)) with h0 | h0
      · rw [h0]
        simpa using Real.log_natCast_nonneg M
      · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hlt.le)
    linarith
  have hmid : ‖∑ m ∈ Ioc M E, rowII α N m‖ ≤ (J:ℝ) * B := by
    rw [hE, sum_Ioc_grid]
    calc ‖∑ i ∈ range J, ∑ m ∈ Ioc (grid M s i) (grid M s (i + 1)), rowII α N m‖
        ≤ ∑ i ∈ range J, B := by
          refine norm_sum_le_of_le _ fun i hi => ?_
          have hiJ : i < J := mem_range.mp hi
          have hlt : grid M s i < T := grid_lt_of_lt_blockCount hiJ
          have hge : M ≤ grid M s i := by
            have := le_grid M s i
            omega
          have hAM : grid M s i * M ≤ N := by
            have h1 : grid M s i ≤ N / M := by omega
            exact (Nat.le_div_iff_mul_le hM0).mp h1
          set A := grid M s i with hA
          have hA2 : 2 * s * Z ^ 8 ≤ A := hM.trans hge
          have hAs : s ≤ A := by
            have : s ≤ s * Z ^ 8 := Nat.le_mul_of_pos_right s hZ8
            have h2 : s * Z ^ 8 ≤ 2 * s * Z ^ 8 := by
              rw [mul_assoc]
              exact Nat.le_mul_of_pos_left _ (by norm_num)
            omega
          have hA0 : 0 < A := lt_of_lt_of_le hs0 hAs
          have hA' : A + (A / s + 1) ≤ 2 * A := by
            have h1 : A / s ≤ A / 2 := Nat.div_le_div_left hs (by norm_num)
            have h2 : 2 ≤ A := hs.trans hAs
            generalize A / s = k at h1 ⊢
            omega
          have hX : s * Z ^ 8 ≤ N / (A + (A / s + 1)) := by
            have h1 : N / (2 * A) ≤ N / (A + (A / s + 1)) :=
              Nat.div_le_div_left hA' (Nat.add_pos_left hA0 _)
            have h2 : M / 2 ≤ N / (2 * A) := by
              have h3 : A * M / (2 * A) ≤ N / (2 * A) := Nat.div_le_div_right hAM
              have h4 : A * M / (2 * A) = M / 2 := by
                rw [mul_comm A M, Nat.mul_div_mul_right _ _ hA0]
              rw [← h4]
              exact h3
            have h5 : s * Z ^ 8 ≤ M / 2 := by
              rw [Nat.le_div_iff_mul_le (by norm_num)]
              calc s * Z ^ 8 * 2 = 2 * s * Z ^ 8 := by ring
                _ ≤ M := hM
            exact h5.trans (h2.trans h1)
          have hdata : BlockData N s A Z :=
            ⟨hs, hZ128, hZs, by
              have h2 : s * Z ^ 8 ≤ 2 * s * Z ^ 8 := by
                rw [mul_assoc]
                exact Nat.le_mul_of_pos_left _ (by norm_num)
              exact h2.trans hA2, hX⟩
          exact hblock A hge hAM hdata
      _ = (J:ℝ) * B := by rw [sum_const, card_range, nsmul_eq_mul]
  have hJle : (J:ℝ) ≤ 2 * s * Real.log N + 1 := by
    refine (blockCount_le hM0 hs0 T).trans ?_
    have hTN : T ≤ N := by
      have h1 : N / M ≤ N / 2 := Nat.div_le_div_left hM2 (by norm_num)
      rw [hT]
      generalize N / M = k at h1 ⊢
      omega
    have hTpos : (0:ℝ) < T := by
      have : 0 < T := by
        rw [hT]
        exact Nat.succ_pos _
      exact_mod_cast this
    have hlog : Real.log (T:ℝ) ≤ Real.log N := Real.log_le_log hTpos (by exact_mod_cast hTN)
    have hs0R : (0:ℝ) ≤ 2 * s := by positivity
    nlinarith
  have hJB : (J:ℝ) * B ≤ (2 * s * Real.log N + 1) * B := mul_le_mul_of_nonneg_right hJle hB
  linarith

end DyadicSign.PrimeRotation
