import GoldbachFormal.Dyadic.PNT.Wiener
import GoldbachFormal.Dyadic.PNT.Unweight

open Nat hiding log
open Finset Filter Real
open ArithmeticFunction hiding log id
open scoped Topology
namespace DyadicSign.PrimeCounts

/-- Counts below `n+1`, hence including the endpoint `n`. -/
theorem count_residue_mul_log_div {q a : ℕ} (hq : 1 ≤ q) (ha : a.Coprime q) (hlt : a < q) :
    Tendsto (fun n : ℕ => (Nat.count (fun p : ℕ => p.Prime ∧ p % q = a) (n+1) : ℝ) *
      log n / n) atTop (𝓝 (1 / (q.totient : ℝ))) := by
  let P := fun n : ℕ => n % q = a
  let W := fun n : ℕ => cumsum (fun k => if P k then Λ k else 0) (n+1)
  have hw := (tendsto_add_atTop_iff_nat 1).mpr (WeakPNT_AP hq ha hlt)
  have hn := tendsto_natCast_div_add_atTop (1 : ℝ)
  have hw' : Tendsto (fun n : ℕ => W n / n) atTop (𝓝 (1 / (q.totient : ℝ))) := by
    convert (hw.div hn (by norm_num)).congr' ?_ using 1
    · simp
    filter_upwards [eventually_gt_atTop 0] with n hn'
    dsimp [W, P]
    push_cast
    field_simp
  have e₁ := (isLittleO_sum_vonMangoldt_with_sum_prime_log_with P).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have e₂ := (isLittleO_card_prime_with_mul_log_sum_prime_log_with P).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  convert ((hw'.sub e₁).add e₂).congr (fun n => ?_) using 1
  · simp
  have heq : W n = ∑ k ∈ Ioc 0 n with P k, Λ k := by
    simp only [W, cumsum, Nat.range_succ_eq_Icc_zero, Icc_eq_cons_Ioc (Nat.zero_le n),
      sum_cons, sum_filter]
    simp
  have hcard : Nat.count (fun p : ℕ => p.Prime ∧ p % q = a) (n+1) =
      #{p ∈ Ioc 0 n | p.Prime ∧ P p} := by
    rw [Nat.count_eq_card_filter_range, Nat.range_succ_eq_Icc_zero]
    congr 1
  simp only [Function.comp_apply, Nat.floor_natCast, id_eq, heq, hcard]
  ring

/-- Exactly half of all primes below a common cutoff are in the Pell residue class in the limit. -/
theorem one_mod_four_share :
    Tendsto (fun n : ℕ => (Nat.count (fun p : ℕ => p.Prime ∧ p % 4 = 1) n : ℝ) /
      (Nat.count Nat.Prime n : ℝ)) atTop (𝓝 (1/2 : ℝ)) := by
  have h₄ := count_residue_mul_log_div (q := 4) (a := 1) (by decide) (by decide) (by decide)
  have h₁ := count_residue_mul_log_div (q := 1) (a := 0) (by decide) (by decide) (by decide)
  simp only [Nat.mod_one, and_true, Nat.totient_one, Nat.cast_one, div_one] at h₁
  rw [show Nat.totient 4 = 2 by decide] at h₄
  apply (tendsto_add_atTop_iff_nat 1).mp
  convert (h₄.div h₁ (by norm_num)).congr' ?_ using 1
  · norm_num
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hpos : 1 < (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_pos hpos
  dsimp
  field_simp

end DyadicSign.PrimeCounts

