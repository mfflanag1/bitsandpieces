import Mathlib.Data.Nat.Periodic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Natural densities from periodic counts. -/

namespace DyadicSign

open Filter Finset
open scoped Topology Classical

/-- The proportion of natural numbers below an increasing cutoff converges to `δ`. -/
def HasNaturalDensity (p : ℕ → Prop) (δ : ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦ (Nat.count p N : ℝ) / N) atTop (𝓝 δ)

private theorem count_blocks (p : ℕ → Prop) {T : ℕ} (hp : Function.Periodic p T) (k r : ℕ) :
    Nat.count p (r + k*T) = Nat.count p r + k * Nat.count p T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.count_add']
    change Nat.count (fun i ↦ p (i + T)) (r + k*T) + Nat.count p T = _
    have hfun : (fun i ↦ p (i + T)) = p := funext hp
    rw [congrArg (fun f : ℕ → Prop ↦ Nat.count f (r+k*T)) hfun]
    rw [ih, Nat.succ_mul]
    omega

/-- A periodic predicate has density equal to the proportion in one period. -/
theorem density_periodic {p : ℕ → Prop} {T : ℕ} (hT : 0 < T)
    (hp : Function.Periodic p T) : HasNaturalDensity p ((Nat.count p T : ℝ) / T) := by
  let a : ℝ := (Nat.count p T : ℝ) / T
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := (div_le_one hT').2 (by exact_mod_cast Nat.count_le p (n := T))
  have ha : a * T = Nat.count p T := div_mul_cancel₀ _ hT'.ne'
  have bounds (N : ℕ) : |(Nat.count p N : ℝ) - a * N| ≤ T := by
    have he := count_blocks p hp (N/T) (N%T)
    rw [Nat.mul_comm (N/T) T, Nat.mod_add_div] at he
    have hn := Nat.mod_add_div N T
    have hn' : (N : ℝ) = (N%T : ℕ) + (T : ℝ) * (N/T : ℕ) := by exact_mod_cast hn.symm
    have he' : (Nat.count p N : ℝ) = (Nat.count p (N%T) : ℝ) +
        (N/T : ℕ) * (Nat.count p T : ℝ) := by exact_mod_cast he
    have hr : ((N%T : ℕ) : ℝ) ≤ T := by exact_mod_cast (Nat.mod_lt N hT).le
    have hc : (Nat.count p (N%T) : ℝ) ≤ (N%T : ℕ) := by exact_mod_cast Nat.count_le p (n := N%T)
    have hsub : (Nat.count p N : ℝ) - a*N = (Nat.count p (N%T) : ℝ) - a*(N%T : ℕ) := by
      rw [he', hn', mul_add, ← mul_assoc, ha]
      ring
    rw [hsub, abs_le]
    constructor <;> nlinarith [mul_nonneg ha0 (Nat.cast_nonneg (N%T) : 0 ≤ ((N%T : ℕ) : ℝ)),
      mul_le_mul_of_nonneg_right ha1 (Nat.cast_nonneg (N%T) : 0 ≤ ((N%T : ℕ) : ℝ)),
      Nat.cast_nonneg (Nat.count p (N%T)) (α := ℝ)]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall := (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).eventually (gt_mem_nhds hε)
  filter_upwards [eventually_gt_atTop 0, hsmall] with N hN hNε
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  change dist ((Nat.count p N : ℝ) / N) a < ε
  have hh : (Nat.count p N : ℝ) / N - a = ((Nat.count p N : ℝ) - a * N) / N := by field_simp
  rw [Real.dist_eq, hh, abs_div, abs_of_pos hN']
  exact lt_of_le_of_lt ((div_le_div_iff_of_pos_right hN').2 (bounds N)) hNε


/-- Translating a predicate by a fixed number of indices preserves its density. -/
theorem density_translate {p : ℕ → Prop} {a : ℝ} (k : ℕ) :
    HasNaturalDensity (fun n ↦ p (n+k)) a ↔ HasNaturalDensity p a := by
  let A := fun n ↦ Nat.count (fun j ↦ p (j+k)) n
  let B := Nat.count p
  have hdiff (n) : |(A n : ℝ) - B n| ≤ k := by
    have h := (Nat.count_add' p n k).symm.trans (Nat.count_add p n k)
    have h1 := Nat.count_le p (n := k)
    have h2 := Nat.count_le (fun j ↦ p (n+j)) (n := k)
    have h' : (A n : ℝ) + Nat.count p k = (B n : ℝ) + Nat.count (fun j ↦ p (n+j)) k := by
      exact_mod_cast h
    have h1' : (Nat.count p k : ℝ) ≤ k := by exact_mod_cast h1
    have h2' : (Nat.count (fun j ↦ p (n+j)) k : ℝ) ≤ k := by exact_mod_cast h2
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (Nat.count p k) (α := ℝ),
      Nat.cast_nonneg (Nat.count (fun j ↦ p (n+j)) k) (α := ℝ)]
  have hlim : Tendsto (fun n : ℕ ↦ ((A n : ℝ) - B n) / n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_gt_atTop 0,
      (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).eventually (gt_mem_nhds hε)] with n hn h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simpa [Real.dist_eq, abs_div, abs_of_pos hn'] using
      lt_of_le_of_lt ((div_le_div_iff_of_pos_right hn').2 (hdiff n)) h
  constructor
  · intro H
    have h := H.sub hlim
    simp only [sub_zero] at h
    apply h.congr
    intro n
    change (A n : ℝ) / n - ((A n : ℝ) - B n) / n = (B n : ℝ) / n
    ring
  · intro H
    have h := H.add hlim
    simp only [add_zero] at h
    apply h.congr
    intro n
    change (B n : ℝ) / n + ((A n : ℝ) - B n) / n = (A n : ℝ) / n
    ring

end DyadicSign
