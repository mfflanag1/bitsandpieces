import GoldbachFormal.Dyadic.Cancellation.TypeII

/-!
# The grid of blocks

The range of `m` in the bilinear sum is covered by consecutive blocks
`(g i, g (i+1)]` with `g (i+1) = g i + ⌊g i / s⌋ + 1`. The blocks have relative
length about `1/s` and at most `2 s log T + 1` of them are needed to reach `T`.
The two ends of the hyperbola outside the grid are bounded trivially.
-/

open Finset
open ArithmeticFunction hiding log

namespace DyadicSign.PrimeRotation

/-- The grid with relative step `1/s` starting at `M`. -/
def grid (M s : ℕ) : ℕ → ℕ
  | 0 => M
  | i + 1 => grid M s i + grid M s i / s + 1

theorem grid_succ (M s i : ℕ) : grid M s (i + 1) = grid M s i + grid M s i / s + 1 := rfl

theorem grid_lt_succ (M s i : ℕ) : grid M s i < grid M s (i + 1) := by
  rw [grid_succ]
  exact Nat.lt_succ_of_le (Nat.le_add_right _ _)

theorem grid_mono (M s : ℕ) : Monotone (grid M s) :=
  monotone_nat_of_le_succ fun i => (grid_lt_succ M s i).le

theorem le_grid (M s i : ℕ) : M + i ≤ grid M s i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [grid_succ]
    have h := Nat.le_add_right (grid M s i) (grid M s i / s)
    omega

theorem sum_Ioc_grid (F : ℕ → ℂ) (M s J : ℕ) :
    ∑ m ∈ Ioc M (grid M s J), F m =
      ∑ i ∈ range J, ∑ m ∈ Ioc (grid M s i) (grid M s (i + 1)), F m := by
  induction J with
  | zero => simp [grid]
  | succ J ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (sum_Ioc_consecutive F (grid_mono M s (Nat.zero_le J)) (grid_lt_succ M s J).le).symm

theorem grid_ge_pow (M : ℕ) {s : ℕ} (hs : 0 < s) (i : ℕ) :
    (M:ℝ) * (1 + 1 / (s:ℝ)) ^ i ≤ grid M s i := by
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  induction i with
  | zero => simp [grid]
  | succ i ih =>
    rw [grid_succ, pow_succ, ← mul_assoc]
    have h1 : (grid M s i : ℝ) / s < ((grid M s i / s : ℕ) : ℝ) + 1 := by
      have := Nat.lt_floor_add_one ((grid M s i : ℝ) / s)
      rwa [Nat.floor_div_eq_div] at this
    have h2 : (M:ℝ) * (1 + 1 / (s:ℝ)) ^ i * (1 + 1 / (s:ℝ)) ≤
        (grid M s i : ℝ) * (1 + 1 / (s:ℝ)) :=
      mul_le_mul_of_nonneg_right ih (by positivity)
    have h3 : (grid M s i : ℝ) * (1 + 1 / (s:ℝ)) = grid M s i + (grid M s i : ℝ) / s := by
      field_simp
    push_cast
    linarith

theorem exists_grid_ge (M s T : ℕ) : ∃ J, T ≤ grid M s J :=
  ⟨T, by have := le_grid M s T; omega⟩

/-- The number of blocks needed to reach `T`. -/
noncomputable def blockCount (M s T : ℕ) : ℕ := Nat.find (exists_grid_ge M s T)

theorem le_grid_blockCount (M s T : ℕ) : T ≤ grid M s (blockCount M s T) :=
  Nat.find_spec (exists_grid_ge M s T)

theorem grid_lt_of_lt_blockCount {M s T i : ℕ} (h : i < blockCount M s T) : grid M s i < T :=
  not_le.mp (Nat.find_min (exists_grid_ge M s T) h)

theorem blockCount_le {M s : ℕ} (hM : 0 < M) (hs : 0 < s) (T : ℕ) :
    (blockCount M s T : ℝ) ≤ 2 * s * Real.log T + 1 := by
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hlogT : 0 ≤ Real.log (T:ℝ) := Real.log_natCast_nonneg T
  rcases Nat.eq_zero_or_pos (blockCount M s T) with h0 | h0
  · rw [h0]
    have : 0 ≤ 2 * (s:ℝ) * Real.log T := by positivity
    simpa using by linarith
  · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have hlt : grid M s i < T := grid_lt_of_lt_blockCount (by omega)
    have hpow : (1 + 1 / (s:ℝ)) ^ i ≤ T := by
      have h1 := grid_ge_pow M hs i
      have h2 : (grid M s i : ℝ) ≤ T := by exact_mod_cast hlt.le
      have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
      have h3 : (1 + 1 / (s:ℝ)) ^ i ≤ (M:ℝ) * (1 + 1 / (s:ℝ)) ^ i :=
        le_mul_of_one_le_left (by positivity) hM1
      linarith
    have hbase : (1:ℝ) < 1 + 1 / (s:ℝ) := by
      have : 0 < 1 / (s:ℝ) := by positivity
      linarith
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hstep : 1 / (2 * (s:ℝ)) ≤ Real.log (1 + 1 / (s:ℝ)) := by
      have h := Real.one_sub_inv_le_log_of_pos (lt_trans one_pos hbase)
      have e : 1 - (1 + 1 / (s:ℝ))⁻¹ = 1 / ((s:ℝ) + 1) := by
        field_simp
        ring
      rw [e] at h
      have h1s : (1:ℝ) ≤ s := by exact_mod_cast hs
      have : 1 / (2 * (s:ℝ)) ≤ 1 / ((s:ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
    have h4 : (i:ℝ) * (1 / (2 * (s:ℝ))) ≤ Real.log T :=
      (mul_le_mul_of_nonneg_left hstep hi0).trans hlog
    have h5 : (i:ℝ) ≤ 2 * s * Real.log T := by
      have h6 : (i:ℝ) * (1 / (2 * (s:ℝ))) = (i:ℝ) / (2 * s) := by ring
      rw [h6, div_le_iff₀ (by positivity)] at h4
      linarith
    rw [hi]
    push_cast
    linarith

/-- Splitting the rows into the two ends and the range covered by the grid. -/
theorem norm_sum_rowII_split (α : ℝ) {N M E : ℕ} (hME : M ≤ E) :
    ‖∑ m ∈ Ioc 0 N, rowII α N m‖ ≤
      (∑ m ∈ Ioc 0 M, ‖rowII α N m‖) + ‖∑ m ∈ Ioc M E, rowII α N m‖ +
        ∑ m ∈ Ioc E N, ‖rowII α N m‖ := by
  rcases le_total E N with hEN | hNE
  · rw [← sum_Ioc_consecutive _ (Nat.zero_le M) (hME.trans hEN),
      ← sum_Ioc_consecutive _ hME hEN, ← add_assoc]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_sum_le _ _) le_rfl)) (norm_sum_le _ _))
  · have hzero : ∑ m ∈ Ioc N E, rowII α N m = 0 :=
      sum_eq_zero fun m hm => rowII_eq_zero_of_lt α (mem_Ioc.mp hm).1
    have h1 : ∑ m ∈ Ioc 0 N, rowII α N m = ∑ m ∈ Ioc 0 E, rowII α N m := by
      rw [← sum_Ioc_consecutive _ (Nat.zero_le N) hNE, hzero, add_zero]
    rw [h1, ← sum_Ioc_consecutive _ (Nat.zero_le M) hME]
    have h2 : 0 ≤ ∑ m ∈ Ioc E N, ‖rowII α N m‖ := sum_nonneg fun _ _ => norm_nonneg _
    have h3 := norm_add_le (∑ m ∈ Ioc 0 M, rowII α N m) (∑ m ∈ Ioc M E, rowII α N m)
    have h4 := norm_sum_le (Ioc 0 M) (fun m => rowII α N m)
    linarith

private theorem const_nonneg' : 0 ≤ Real.log 4 + 4 := by
  have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  linarith

theorem sum_vonMangoldt_mul_le (N K : ℕ) :
    ∑ m ∈ Ioc 0 K, Λ m * ∑ n ∈ Ioc 0 (N / m), Λ n ≤
      (Real.log 4 + 4) * N * (Real.log K + (Real.log 4 + 4)) := by
  have hc := const_nonneg'
  calc ∑ m ∈ Ioc 0 K, Λ m * ∑ n ∈ Ioc 0 (N / m), Λ n
      ≤ ∑ m ∈ Ioc 0 K, Λ m * ((Real.log 4 + 4) * ((N:ℝ) / m)) :=
        sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ((sum_vonMangoldt_le _).trans
          (mul_le_mul_of_nonneg_left Nat.cast_div_le hc)) vonMangoldt_nonneg
    _ = (Real.log 4 + 4) * N * ∑ m ∈ Ioc 0 K, Λ m / m := by
        rw [mul_sum]
        exact sum_congr rfl fun m _ => by ring
    _ ≤ (Real.log 4 + 4) * N * (Real.log K + (Real.log 4 + 4)) :=
        mul_le_mul_of_nonneg_left (sum_vonMangoldt_div_le K) (by positivity)

/-- The rows with small `m`. -/
theorem sum_norm_rowII_low_le (α : ℝ) (N M : ℕ) :
    ∑ m ∈ Ioc 0 M, ‖rowII α N m‖ ≤
      (Real.log 4 + 4) * N * (Real.log M + (Real.log 4 + 4)) :=
  (sum_le_sum fun m _ => norm_rowII_le α N m).trans (sum_vonMangoldt_mul_le N M)

/-- Exchanging the roles of the two variables on the tail of the hyperbola. -/
theorem sum_hyperbola_tail_le (N E : ℕ) (F : ℕ → ℝ) (hF : ∀ k, 0 ≤ F k) :
    ∑ m ∈ Ioc E N, F m * ∑ n ∈ Ioc 0 (N / m), F n ≤
      ∑ n ∈ Ioc 0 (N / (E + 1)), F n * ∑ m ∈ Ioc 0 (N / n), F m := by
  set K := N / (E + 1) with hK
  have h1 : ∀ m ∈ Ioc E N, F m * ∑ n ∈ Ioc 0 (N / m), F n =
      ∑ n ∈ Ioc 0 K, if n ≤ N / m then F m * F n else 0 := by
    intro m hm
    obtain ⟨hm1, -⟩ := mem_Ioc.mp hm
    have hmK : N / m ≤ K := Nat.div_le_div_left (by omega) (by omega)
    rw [mul_sum, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [mem_Ioc, mem_filter]
    constructor
    · rintro ⟨h0, hn⟩
      exact ⟨⟨h0, hn.trans hmK⟩, hn⟩
    · rintro ⟨⟨h0, -⟩, hn⟩
      exact ⟨h0, hn⟩
  have h2 : ∀ n ∈ Ioc 0 K, (∑ m ∈ Ioc 0 N, if n ≤ N / m then F m * F n else 0) =
      F n * ∑ m ∈ Ioc 0 (N / n), F m := by
    intro n hn
    have hn0 : 0 < n := (mem_Ioc.mp hn).1
    rw [← sum_filter, mul_sum]
    refine sum_congr ?_ fun m _ => mul_comm _ _
    ext m
    simp only [mem_Ioc, mem_filter]
    constructor
    · rintro ⟨⟨h0, -⟩, hnm⟩
      refine ⟨h0, ?_⟩
      rw [Nat.le_div_iff_mul_le hn0]
      have := (Nat.le_div_iff_mul_le h0).mp hnm
      rwa [mul_comm]
    · rintro ⟨h0, hm⟩
      have hmn : m * n ≤ N := (Nat.le_div_iff_mul_le hn0).mp hm
      refine ⟨⟨h0, ?_⟩, ?_⟩
      · exact (Nat.le_mul_of_pos_right m hn0).trans hmn
      · rw [Nat.le_div_iff_mul_le h0, mul_comm]
        exact hmn
  calc ∑ m ∈ Ioc E N, F m * ∑ n ∈ Ioc 0 (N / m), F n
      = ∑ m ∈ Ioc E N, ∑ n ∈ Ioc 0 K, if n ≤ N / m then F m * F n else 0 :=
        sum_congr rfl h1
    _ ≤ ∑ m ∈ Ioc 0 N, ∑ n ∈ Ioc 0 K, if n ≤ N / m then F m * F n else 0 := by
        refine sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le E)) ?_
        intro m _ _
        refine sum_nonneg fun n _ => ?_
        split_ifs
        · exact mul_nonneg (hF m) (hF n)
        · exact le_rfl
    _ = ∑ n ∈ Ioc 0 K, ∑ m ∈ Ioc 0 N, if n ≤ N / m then F m * F n else 0 := sum_comm
    _ = ∑ n ∈ Ioc 0 K, F n * ∑ m ∈ Ioc 0 (N / n), F m := sum_congr rfl h2

/-- The rows with large `m`. -/
theorem sum_norm_rowII_high_le (α : ℝ) (N E : ℕ) :
    ∑ m ∈ Ioc E N, ‖rowII α N m‖ ≤
      (Real.log 4 + 4) * N * (Real.log ((N / (E + 1) : ℕ) : ℝ) + (Real.log 4 + 4)) :=
  ((sum_le_sum fun m _ => norm_rowII_le α N m).trans
    (sum_hyperbola_tail_le N E (fun k => Λ k) fun _ => vonMangoldt_nonneg)).trans
    (sum_vonMangoldt_mul_le N _)

end DyadicSign.PrimeRotation
