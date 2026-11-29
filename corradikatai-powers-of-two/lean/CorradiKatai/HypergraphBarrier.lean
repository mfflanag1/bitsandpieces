import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Sharp `1/9` Universal Hypergraph & Multi-Band Architectural Barrier

Formalizes the elementary and linear-programming core of Theorem 4 of
*Unconditional, Self-Contained Finite-Range Divisor-Graph Trace Bounds
and Effective Polynomial Corrádi–Kátai Estimates at 2^k*:

1. General `r`-term AM–GM bound (`r ≥ 2`) for `r`-uniform divisor-hypergraph
   kernels with arbitrary positive vertex weights `A_1, ..., A_r > 0`:
     `∏ j, A_j^(1/r) / (1 + A_j) ≤ (r - 1)^(r - 1) / r^r`,
   with unique attainment at `A_j = 1 / (r - 1)` and strict inequality otherwise.
2. Strict monotonicity of `f*(r) = (r - 1)^(r - 1) / r^r` for `r ≥ 2`, proving
   unique maximality `f*(2) = 1/4` at `r = 2`.
3. Exact 2-band and `K`-band charging LP barrier `γ_gr / ε ≤ 1/9` (`c* / ε ≤ 2/9`).
4. Exact rational rate ceilings `1/14718` (Iwaniec-Effective) and `4/441`
   (KMT-1.3 Abel), together with their comparison against the unsharpened `1/41`
   ceilings (`1/62782` and `4/1881`).
-/

namespace CorradiKatai
namespace HypergraphBarrier

open scoped BigOperators

/-- The optimal single-hyperedge saving factor `f*(r) = (r - 1)^(r - 1) / r^r`. -/
noncomputable def hypergraphCeiling (r : ℕ) : ℝ :=
  ((r : ℝ) - 1) ^ (r - 1) / (r : ℝ) ^ r

/-- Strict Bernoulli inequality: for `2 ≤ n`, `-1 ≤ t`, `t ≠ 0`, `1 + n * t < (1 + t) ^ n`. -/
private lemma bernoulli_strict {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : -1 ≤ t) (hne : t ≠ 0) :
    1 + (n : ℝ) * t < (1 + t) ^ n := by
  by_cases hneg : t = -1
  · subst hneg
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow : (1 + (-1 : ℝ)) ^ n = 0 := by
      rw [show (1 + (-1 : ℝ)) = 0 by ring]
      exact zero_pow (by omega)
    rw [hpow]
    linarith
  · have h1t : 0 < 1 + t := by
      have : -1 < t := lt_of_le_of_ne ht (Ne.symm hneg)
      linarith
    induction n, hn using Nat.le_induction with
    | base =>
      have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero hne
      push_cast
      nlinarith
    | succ k hk ih =>
      have hk_pos : (0 : ℝ) < k := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero hne
      calc
        1 + ((k + 1 : ℕ) : ℝ) * t
            = 1 + ((k : ℝ) + 1) * t := by push_cast; ring
        _ < (1 + (k : ℝ) * t) * (1 + t) := by nlinarith
        _ < (1 + t) ^ k * (1 + t) := mul_lt_mul_of_pos_right ih h1t
        _ = (1 + t) ^ (k + 1) := by rw [pow_succ]

/-- Single-factor power form of the `r`-term AM–GM inequality (`r ≥ 2`, `A ≥ 0`):
`r^r * A ≤ (r - 1)^(r - 1) * (1 + A)^r`. -/
theorem single_factor_pow_bound {r : ℕ} (hr : 2 ≤ r) {A : ℝ} (hA : 0 ≤ A) :
    (r : ℝ) ^ r * A ≤ ((r : ℝ) - 1) ^ (r - 1) * (1 + A) ^ r := by
  have hr_pos : (0 : ℝ) < r := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  set t : ℝ := (((r : ℝ) - 1) * A - 1) / (r : ℝ)
  have ht : -2 ≤ t := by
    dsimp [t]
    rw [le_div_iff₀ hr_pos]
    nlinarith
  have hbern : 1 + (r : ℝ) * t ≤ (1 + t) ^ r := one_add_mul_le_pow ht r
  have h1t : 1 + t = (((r : ℝ) - 1) / (r : ℝ)) * (1 + A) := by
    dsimp [t]
    field_simp [hr_pos.ne']
    ring
  have h1rt : 1 + (r : ℝ) * t = ((r : ℝ) - 1) * A := by
    dsimp [t]
    field_simp [hr_pos.ne']
    ring
  rw [h1t, h1rt, mul_pow, div_pow] at hbern
  have hpow_pos : 0 < (r : ℝ) ^ r := pow_pos hr_pos r
  have hmul : (r : ℝ) ^ r * (((r : ℝ) - 1) * A) ≤ ((r : ℝ) - 1) ^ r * (1 + A) ^ r := by
    have := mul_le_mul_of_nonneg_left hbern hpow_pos.le
    have hsimp : (r : ℝ) ^ r * (((r : ℝ) - 1) ^ r / (r : ℝ) ^ r * (1 + A) ^ r) =
        ((r : ℝ) - 1) ^ r * (1 + A) ^ r := by
      field_simp [hpow_pos.ne']
    linarith
  have hpow_split : ((r : ℝ) - 1) ^ r = ((r : ℝ) - 1) * ((r : ℝ) - 1) ^ (r - 1) := by
    cases r with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  rw [hpow_split] at hmul
  nlinarith

/-- Strict single-factor power bound when `A ≠ 1 / (r - 1)`. -/
theorem single_factor_pow_strict {r : ℕ} (hr : 2 ≤ r) {A : ℝ} (hA : 0 ≤ A)
    (hne : A ≠ 1 / ((r : ℝ) - 1)) :
    (r : ℝ) ^ r * A < ((r : ℝ) - 1) ^ (r - 1) * (1 + A) ^ r := by
  have hr_pos : (0 : ℝ) < r := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  set t : ℝ := (((r : ℝ) - 1) * A - 1) / (r : ℝ)
  have ht : -1 ≤ t := by
    dsimp [t]
    rw [le_div_iff₀ hr_pos]
    nlinarith
  have ht_ne : t ≠ 0 := by
    intro h0
    dsimp [t] at h0
    rw [div_eq_zero_iff] at h0
    rcases h0 with hnum | hden
    · apply hne
      have : ((r : ℝ) - 1) * A = 1 := by linarith
      field_simp [hr1_pos.ne']
      linarith
    · exact hr_pos.ne' hden
  have hbern : 1 + (r : ℝ) * t < (1 + t) ^ r := bernoulli_strict hr ht ht_ne
  have h1t : 1 + t = (((r : ℝ) - 1) / (r : ℝ)) * (1 + A) := by
    dsimp [t]
    field_simp [hr_pos.ne']
    ring
  have h1rt : 1 + (r : ℝ) * t = ((r : ℝ) - 1) * A := by
    dsimp [t]
    field_simp [hr_pos.ne']
    ring
  rw [h1t, h1rt, mul_pow, div_pow] at hbern
  have hpow_pos : 0 < (r : ℝ) ^ r := pow_pos hr_pos r
  have hmul : (r : ℝ) ^ r * (((r : ℝ) - 1) * A) < ((r : ℝ) - 1) ^ r * (1 + A) ^ r := by
    have := mul_lt_mul_of_pos_left hbern hpow_pos
    have hsimp : (r : ℝ) ^ r * (((r : ℝ) - 1) ^ r / (r : ℝ) ^ r * (1 + A) ^ r) =
        ((r : ℝ) - 1) ^ r * (1 + A) ^ r := by
      field_simp [hpow_pos.ne']
    linarith
  have hpow_split : ((r : ℝ) - 1) ^ r = ((r : ℝ) - 1) * ((r : ℝ) - 1) ^ (r - 1) := by
    cases r with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  rw [hpow_split] at hmul
  nlinarith

/-- Single-factor real-power bound `A^(1/r) / (1 + A) ≤ (hypergraphCeiling r)^(1/r)`. -/
theorem single_factor_rpow_bound {r : ℕ} (hr : 2 ≤ r) {A : ℝ} (hA : 0 < A) :
    A ^ ((1 : ℝ) / (r : ℝ)) / (1 + A) ≤ (hypergraphCeiling r) ^ ((1 : ℝ) / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < r := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have h1A_pos : 0 < 1 + A := by linarith
  have hceil_pos : 0 < hypergraphCeiling r := by
    dsimp [hypergraphCeiling]
    have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    exact div_pos (pow_pos hr1_pos (r - 1)) (pow_pos hr_pos r)
  have hpow : A / (1 + A) ^ r ≤ hypergraphCeiling r := by
    dsimp [hypergraphCeiling]
    rw [div_le_div_iff₀ (pow_pos h1A_pos r) (pow_pos hr_pos r)]
    have h := single_factor_pow_bound hr hA.le
    linarith
  have hrpow := Real.rpow_le_rpow (div_nonneg hA.le (pow_pos h1A_pos r).le) hpow
    (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))
  have hLHS : (A / (1 + A) ^ r) ^ ((1 : ℝ) / (r : ℝ)) = A ^ ((1 : ℝ) / (r : ℝ)) / (1 + A) := by
    rw [Real.div_rpow hA.le (pow_pos h1A_pos r).le]
    congr 1
    rw [← Real.rpow_natCast (1 + A) r, ← Real.rpow_mul h1A_pos.le]
    have : (r : ℝ) * (1 / (r : ℝ)) = 1 := by field_simp [hr_pos.ne']
    rw [this, Real.rpow_one]
  rwa [hLHS] at hrpow

/-- Strict single-factor real-power bound when `A ≠ 1 / (r - 1)`. -/
theorem single_factor_rpow_strict {r : ℕ} (hr : 2 ≤ r) {A : ℝ} (hA : 0 < A)
    (hne : A ≠ 1 / ((r : ℝ) - 1)) :
    A ^ ((1 : ℝ) / (r : ℝ)) / (1 + A) < (hypergraphCeiling r) ^ ((1 : ℝ) / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < r := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have h1A_pos : 0 < 1 + A := by linarith
  have hpow : A / (1 + A) ^ r < hypergraphCeiling r := by
    dsimp [hypergraphCeiling]
    rw [div_lt_div_iff₀ (pow_pos h1A_pos r) (pow_pos hr_pos r)]
    have h := single_factor_pow_strict hr hA.le hne
    linarith
  have hrpow := Real.rpow_lt_rpow (div_nonneg hA.le (pow_pos h1A_pos r).le) hpow
    (by positivity : (0 : ℝ) < 1 / (r : ℝ))
  have hLHS : (A / (1 + A) ^ r) ^ ((1 : ℝ) / (r : ℝ)) = A ^ ((1 : ℝ) / (r : ℝ)) / (1 + A) := by
    rw [Real.div_rpow hA.le (pow_pos h1A_pos r).le]
    congr 1
    rw [← Real.rpow_natCast (1 + A) r, ← Real.rpow_mul h1A_pos.le]
    have : (r : ℝ) * (1 / (r : ℝ)) = 1 := by field_simp [hr_pos.ne']
    rw [this, Real.rpow_one]
  rwa [hLHS] at hrpow

/-- Theorem 4 (Part 1): General `r`-uniform hypergraph AM–GM bound for arbitrary positive
vertex weights `A : Fin r → ℝ`. -/
theorem hypergraph_amgm_bound {r : ℕ} (hr : 2 ≤ r) (A : Fin r → ℝ) (hA : ∀ j, 0 < A j) :
    (∏ j : Fin r, (A j) ^ ((1 : ℝ) / (r : ℝ)) / (1 + A j)) ≤ hypergraphCeiling r := by
  have hr_pos : (0 : ℝ) < r := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hceil_pos : 0 < hypergraphCeiling r := by
    dsimp [hypergraphCeiling]
    have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    exact div_pos (pow_pos hr1_pos (r - 1)) (pow_pos hr_pos r)
  have hprod :
      (∏ j : Fin r, (A j) ^ ((1 : ℝ) / (r : ℝ)) / (1 + A j)) ≤
        ∏ _j : Fin r, (hypergraphCeiling r) ^ ((1 : ℝ) / (r : ℝ)) := by
    apply Finset.prod_le_prod
    · intro j _
      exact div_nonneg (Real.rpow_nonneg (hA j).le _) (by linarith [hA j])
    · intro j _
      exact single_factor_rpow_bound hr (hA j)
  refine hprod.trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
    ← Real.rpow_mul hceil_pos.le]
  have : (1 : ℝ) / (r : ℝ) * (r : ℝ) = 1 := by field_simp [hr_pos.ne']
  rw [this, Real.rpow_one]

/-- Strict inequality in Theorem 4 (Part 1) whenever some `A_j ≠ 1 / (r - 1)`. -/
theorem hypergraph_amgm_strict {r : ℕ} (hr : 2 ≤ r) (A : Fin r → ℝ) (hA : ∀ j, 0 < A j)
    (hne : ∃ j, A j ≠ 1 / ((r : ℝ) - 1)) :
    (∏ j : Fin r, (A j) ^ ((1 : ℝ) / (r : ℝ)) / (1 + A j)) < hypergraphCeiling r := by
  have hr_pos : (0 : ℝ) < r := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hceil_pos : 0 < hypergraphCeiling r := by
    dsimp [hypergraphCeiling]
    have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    exact div_pos (pow_pos hr1_pos (r - 1)) (pow_pos hr_pos r)
  obtain ⟨j0, hj0⟩ := hne
  have hprod :
      (∏ j : Fin r, (A j) ^ ((1 : ℝ) / (r : ℝ)) / (1 + A j)) <
        ∏ _j : Fin r, (hypergraphCeiling r) ^ ((1 : ℝ) / (r : ℝ)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
    have hlt0 : (A j0) ^ ((1 : ℝ) / (r : ℝ)) / (1 + A j0) <
        (hypergraphCeiling r) ^ ((1 : ℝ) / (r : ℝ)) :=
      single_factor_rpow_strict hr (hA j0) hj0
    have hle_rest :
        (∏ j ∈ Finset.univ.erase j0, (A j) ^ ((1 : ℝ) / (r : ℝ)) / (1 + A j)) ≤
          ∏ _j ∈ Finset.univ.erase j0, (hypergraphCeiling r) ^ ((1 : ℝ) / (r : ℝ)) := by
      apply Finset.prod_le_prod
      · intro j _
        exact div_nonneg (Real.rpow_nonneg (hA j).le _) (by linarith [hA j])
      · intro j _
        exact single_factor_rpow_bound hr (hA j)
    have hpos_rest :
        0 < ∏ _j ∈ Finset.univ.erase j0, (hypergraphCeiling r) ^ ((1 : ℝ) / (r : ℝ)) :=
      Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hceil_pos _
    have hnn0 : 0 ≤ (A j0) ^ ((1 : ℝ) / (r : ℝ)) / (1 + A j0) :=
      div_nonneg (Real.rpow_nonneg (hA j0).le _) (by linarith [hA j0])
    calc
      (A j0) ^ ((1 : ℝ) / (r : ℝ)) / (1 + A j0) *
          (∏ j ∈ Finset.univ.erase j0, (A j) ^ ((1 : ℝ) / (r : ℝ)) / (1 + A j))
          ≤ (A j0) ^ ((1 : ℝ) / (r : ℝ)) / (1 + A j0) *
              (∏ _j ∈ Finset.univ.erase j0, (hypergraphCeiling r) ^ ((1 : ℝ) / (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hle_rest hnn0
      _ < (hypergraphCeiling r) ^ ((1 : ℝ) / (r : ℝ)) *
            (∏ _j ∈ Finset.univ.erase j0, (hypergraphCeiling r) ^ ((1 : ℝ) / (r : ℝ))) :=
          mul_lt_mul_of_pos_right hlt0 hpos_rest
  refine hprod.trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
    ← Real.rpow_mul hceil_pos.le]
  have : (1 : ℝ) / (r : ℝ) * (r : ℝ) = 1 := by field_simp [hr_pos.ne']
  rw [this, Real.rpow_one]

/-- Equality attainment in Theorem 4 (Part 1) at the uniform point `A_j = 1 / (r - 1)`. -/
theorem hypergraph_amgm_attained {r : ℕ} (hr : 2 ≤ r) :
    (∏ _j : Fin r, (1 / ((r : ℝ) - 1)) ^ ((1 : ℝ) / (r : ℝ)) / (1 + 1 / ((r : ℝ) - 1))) =
      hypergraphCeiling r := by
  have hr_pos : (0 : ℝ) < r := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / ((r : ℝ) - 1))]
  have hmul : (1 : ℝ) / (r : ℝ) * (r : ℝ) = 1 := by field_simp [hr_pos.ne']
  rw [hmul, Real.rpow_one]
  have h1 : 1 + 1 / ((r : ℝ) - 1) = (r : ℝ) / ((r : ℝ) - 1) := by
    field_simp [hr1_pos.ne']
    ring
  rw [h1, div_pow]
  dsimp [hypergraphCeiling]
  have hpow_split : ((r : ℝ) - 1) ^ r = ((r : ℝ) - 1) * ((r : ℝ) - 1) ^ (r - 1) := by
    cases r with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  rw [hpow_split]
  field_simp [hr1_pos.ne', (pow_pos hr_pos r).ne']

theorem hypergraphCeiling_two : hypergraphCeiling 2 = 1 / 4 := by
  dsimp [hypergraphCeiling]
  norm_num

theorem hypergraphCeiling_three : hypergraphCeiling 3 = 4 / 27 := by
  dsimp [hypergraphCeiling]
  norm_num

theorem hypergraphCeiling_four : hypergraphCeiling 4 = 27 / 256 := by
  dsimp [hypergraphCeiling]
  norm_num

/-- Strict decrease `f*(r + 1) < f*(r)` for all `r ≥ 2`, proved algebraically via Bernoulli. -/
theorem hypergraphCeiling_strict_step {r : ℕ} (hr : 2 ≤ r) :
    hypergraphCeiling (r + 1) < hypergraphCeiling r := by
  have hr_pos : (0 : ℝ) < r := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hr_plus_pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  dsimp [hypergraphCeiling]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [div_lt_div_iff₀ (pow_pos hr_plus_pos (r + 1)) (pow_pos hr_pos r)]
  -- Need: r^r * r^r < (r - 1)^(r - 1) * (r + 1)^(r + 1).
  -- Multiply by (r - 1) > 0: equivalent to (r - 1) * r^(2r) < (r + 1) * (r^2 - 1)^r.
  set x : ℝ := -(1 / (r : ℝ) ^ 2)
  have hx : -2 ≤ x := by
    dsimp [x]
    have : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    have hdiv : 1 / (r : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos hr_pos 2)]
      exact this
    linarith
  have hbern : 1 + (r : ℝ) * x ≤ (1 + x) ^ r := one_add_mul_le_pow hx r
  have h1x : 1 + x = ((r : ℝ) ^ 2 - 1) / (r : ℝ) ^ 2 := by
    dsimp [x]
    field_simp [(pow_pos hr_pos 2).ne']
    ring
  have h1rx : 1 + (r : ℝ) * x = ((r : ℝ) - 1) / (r : ℝ) := by
    dsimp [x]
    field_simp [hr_pos.ne']
    ring
  rw [h1x, h1rx, div_pow] at hbern
  have hr2_pow : ((r : ℝ) ^ 2) ^ r = (r : ℝ) ^ r * (r : ℝ) ^ r := by
    rw [← pow_mul, two_mul, pow_add]
  rw [hr2_pow] at hbern
  have hprod_pos : 0 < (r : ℝ) ^ r * (r : ℝ) ^ r := mul_pos (pow_pos hr_pos r) (pow_pos hr_pos r)
  have hstep1 : (((r : ℝ) - 1) / (r : ℝ)) * ((r : ℝ) ^ r * (r : ℝ) ^ r) ≤
      ((r : ℝ) ^ 2 - 1) ^ r := by
    have := mul_le_mul_of_nonneg_right hbern hprod_pos.le
    have hsimp : ((r : ℝ) ^ 2 - 1) ^ r / ((r : ℝ) ^ r * (r : ℝ) ^ r) *
        ((r : ℝ) ^ r * (r : ℝ) ^ r) = ((r : ℝ) ^ 2 - 1) ^ r := by
      field_simp [hprod_pos.ne']
    linarith
  have hstep2 : ((r : ℝ) - 1) * ((r : ℝ) ^ r * (r : ℝ) ^ r) <
      ((r : ℝ) + 1) * ((r : ℝ) ^ 2 - 1) ^ r := by
    have hlt : ((r : ℝ) - 1) * ((r : ℝ) ^ r * (r : ℝ) ^ r) <
        ((r : ℝ) + 1) * ((((r : ℝ) - 1) / (r : ℝ)) * ((r : ℝ) ^ r * (r : ℝ) ^ r)) := by
      have hratio : ((r : ℝ) - 1) < ((r : ℝ) + 1) * (((r : ℝ) - 1) / (r : ℝ)) := by
        have h1 : ((r : ℝ) - 1) * (r : ℝ) < ((r : ℝ) + 1) * ((r : ℝ) - 1) := by nlinarith
        rw [mul_div_assoc', lt_div_iff₀ hr_pos]
        linarith
      nlinarith [mul_lt_mul_of_pos_right hratio hprod_pos]
    exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left hstep1 hr_plus_pos.le)
  have hfactor : ((r : ℝ) + 1) * ((r : ℝ) ^ 2 - 1) ^ r =
      ((r : ℝ) - 1) * (((r : ℝ) - 1) ^ (r - 1) * ((r : ℝ) + 1) ^ (r + 1)) := by
    have hdiff : (r : ℝ) ^ 2 - 1 = ((r : ℝ) - 1) * ((r : ℝ) + 1) := by ring
    rw [hdiff, mul_pow]
    have hpow_split : ((r : ℝ) - 1) ^ r = ((r : ℝ) - 1) * ((r : ℝ) - 1) ^ (r - 1) := by
      cases r with
      | zero => omega
      | succ k => simp [pow_succ, mul_comm]
    rw [hpow_split, pow_succ]
    ring
  rw [hfactor] at hstep2
  nlinarith

/-- For every `r ≥ 2`, `hypergraphCeiling r ≤ 1 / 4`. -/
theorem hypergraphCeiling_le_quarter {r : ℕ} (hr : 2 ≤ r) :
    hypergraphCeiling r ≤ 1 / 4 := by
  induction r, hr using Nat.le_induction with
  | base => exact hypergraphCeiling_two.le
  | succ k hk ih => exact (hypergraphCeiling_strict_step hk).le.trans ih

/-- Unique maximality at `r = 2`: `hypergraphCeiling r = 1 / 4 ↔ r = 2`. -/
theorem hypergraphCeiling_unique_max_two {r : ℕ} (hr : 2 ≤ r) :
    hypergraphCeiling r = 1 / 4 ↔ r = 2 := by
  have hlt3 : ∀ m : ℕ, 3 ≤ m → hypergraphCeiling m < 1 / 4 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      rw [hypergraphCeiling_three]
      norm_num
    | succ k hk ih =>
      exact (hypergraphCeiling_strict_step (by omega)).trans ih
  constructor
  · intro heq
    by_contra hne
    have h3 : 3 ≤ r := by omega
    linarith [hlt3 r h3]
  · intro h
    subst h
    exact hypergraphCeiling_two

/-- Exact 2-band charging LP barrier: `γ_gr / ε ≤ 1 / 9`. -/
theorem two_band_one_ninth_barrier {ε η γ : ℝ} (hε : 0 < ε)
    (h_good : γ ≤ (1 / 4 : ℝ) * (ε - η) - η) (h_raw : γ ≤ η) :
    γ / ε ≤ 1 / 9 := by
  rw [div_le_iff₀ hε]
  linarith

/-- Equivalent `c* = 2 γ_gr` form: `c* / ε ≤ 2 / 9`. -/
theorem two_band_cstar_two_ninths {ε η γ : ℝ} (hε : 0 < ε)
    (h_good : γ ≤ (1 / 4 : ℝ) * (ε - η) - η) (h_raw : γ ≤ η) :
    (2 * γ) / ε ≤ 2 / 9 := by
  have h := two_band_one_ninth_barrier hε h_good h_raw
  rw [mul_div_assoc]
  linarith

/-- Theorem 4 (Part 2): Exact `K`-band + `r`-uniform hypergraph charging simplex barrier.
For any `r ≥ 2`, any `K` core bands with total mass `η_tot = ∑ η_i` and center mass `ε_Z`
satisfying `η_tot + ε_Z ≤ ε`, the graph saving obeys
`γ / ε ≤ f*(r) / (2 + f*(r)) ≤ 1 / 9`. -/
theorem k_band_hypergraph_barrier {r K : ℕ} (hr : 2 ≤ r) {ε ε_Z γ : ℝ} (η : Fin K → ℝ)
    (hε : 0 < ε) (hsum : (∑ i : Fin K, η i) + ε_Z ≤ ε)
    (h_good : γ ≤ hypergraphCeiling r * ε_Z - ∑ i : Fin K, η i)
    (h_raw : γ ≤ ∑ i : Fin K, η i) :
    γ / ε ≤ hypergraphCeiling r / (2 + hypergraphCeiling r) ∧
      hypergraphCeiling r / (2 + hypergraphCeiling r) ≤ 1 / 9 := by
  set f := hypergraphCeiling r
  set η_tot := ∑ i : Fin K, η i
  have hf_pos : 0 < f := by
    dsimp [f, hypergraphCeiling]
    have hr_pos : (0 : ℝ) < r := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    exact div_pos (pow_pos hr1_pos (r - 1)) (pow_pos hr_pos r)
  have hf_le : f ≤ 1 / 4 := hypergraphCeiling_le_quarter hr
  have h2f_pos : 0 < 2 + f := by linarith
  have h_good' : γ ≤ f * (ε - η_tot) - η_tot := by
    have hεZ : ε_Z ≤ ε - η_tot := by linarith
    have := mul_le_mul_of_nonneg_left hεZ hf_pos.le
    linarith
  constructor
  · rw [div_le_iff₀ hε]
    -- (2 + f) * γ = γ + (1 + f) * γ ≤ (f * ε - (1 + f) * η_tot) + (1 + f) * η_tot = f * ε
    have hcomb : (2 + f) * γ ≤ f * ε := by
      have h1 : (1 + f) * γ ≤ (1 + f) * η_tot :=
        mul_le_mul_of_nonneg_left h_raw (by linarith)
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ h2f_pos]
    linarith
  · rw [div_le_div_iff₀ h2f_pos (by norm_num : (0 : ℝ) < 9)]
    linarith

/-- Exact rational Iwaniec-Effective ceiling under the sharp `1/9` barrier:
for ANY `ε, γ, κ_Z ∈ ℚ` obeying `γ ≤ (1/9) ε`, `γ ≤ κ_Z`, and the KMT Prop. 9.2 floor
`(15/4) ε + 3 κ_Z ≤ (1 - ε) / 200`, the `C(2^k)` exponent satisfies `γ / 2 ≤ 1 / 14718`. -/
theorem iwaniec_effective_ceiling_one_ninth {ε γ κ_Z : ℚ}
    (hγ_le : γ ≤ (1 / 9 : ℚ) * ε) (hκ_ge : γ ≤ κ_Z)
    (hfloor : (15 / 4 : ℚ) * ε + 3 * κ_Z ≤ (1 - ε) / 200) :
    γ / 2 ≤ 1 / 14718 := by
  linarith

/-- Exact attainment of the `1/14718` Iwaniec-Effective ceiling at `ε = 3/2453`, `γ = κ_Z = 1/7359`. -/
theorem iwaniec_effective_ceiling_attained :
    let ε : ℚ := 3 / 2453
    let γ : ℚ := 1 / 7359
    let κ_Z : ℚ := 1 / 7359
    γ = (1 / 9 : ℚ) * ε ∧ (15 / 4 : ℚ) * ε + 3 * κ_Z = (1 - ε) / 200 ∧ γ / 2 = 1 / 14718 := by
  norm_num

/-- Exact rational KMT-1.3 Abel ceiling under the sharp `1/9` barrier:
for ANY `0 < ε`, `0 < γ ≤ (1/9) ε`, and `γ ≤ κ_Z`,
`γ / (3 * ((15/4) ε + 3 κ_Z)) ≤ 4 / 441`. -/
theorem kmt13_abel_ceiling_one_ninth {ε γ κ_Z : ℚ}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ (1 / 9 : ℚ) * ε) (hκ_ge : γ ≤ κ_Z) :
    γ / (3 * ((15 / 4 : ℚ) * ε + 3 * κ_Z)) ≤ 4 / 441 := by
  have hden : (0 : ℚ) < 3 * ((15 / 4 : ℚ) * ε + 3 * κ_Z) := by linarith
  rw [div_le_div_iff₀ hden (by norm_num : (0 : ℚ) < 441)]
  linarith

/-- Exact attainment of the `4/441` KMT-1.3 Abel ceiling at `γ = κ_Z = (1/9) ε`. -/
theorem kmt13_abel_ceiling_attained {ε : ℚ} (hε : 0 < ε) :
    ((1 / 9 : ℚ) * ε) / (3 * ((15 / 4 : ℚ) * ε + 3 * ((1 / 9 : ℚ) * ε))) = 4 / 441 := by
  field_simp [hε.ne']
  ring

/-- Exact rational comparison showing the sharp `1/9` ceilings improve over the unsharpened `1/41`
ceilings (`1/62782` and `4/1881`) by more than `4.26x`. -/
theorem ceiling_boost_over_one_fortyfirst :
    (1 / 14718 : ℚ) > (426 / 100 : ℚ) * (1 / 62782) ∧
      (4 / 441 : ℚ) > (426 / 100 : ℚ) * (4 / 1881) := by
  norm_num

end HypergraphBarrier
end CorradiKatai
