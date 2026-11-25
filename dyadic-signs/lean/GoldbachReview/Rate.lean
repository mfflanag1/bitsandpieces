import GoldbachReview.SieveRate

/-!
# A logarithmic rate for Theorem 1.1 (review module, 2026-11-25)

Assembly of `SieveRate.lean`: if a set `S` of primes has share at least `c` among the
primes from some point on, then the `S`-free integers up to `X` number at most
`C X (log X)^(-c)`. Applied to the Pell seeds this gives a rate for the exceptional
exponents of Theorem 1.1, with exponent the (non-explicit) Lean seed share `c`,
not the manuscript's `σ_p`.
-/

open Finset Filter
open scoped Classical

namespace DyadicSign.Review
open PrimeRotation

theorem sum_prime_inv_split (S : ℕ → Prop) (hS : ∀ ℓ, S ℓ → ℓ.Prime) (X : ℕ) :
    ∑ p ∈ Ioc 0 X with p.Prime, (p : ℝ)⁻¹ =
      ∑ p ∈ Ioc 0 X with S p, (p : ℝ)⁻¹ + ∑ p ∈ Ioc 0 X with p.Prime ∧ ¬ S p, (p : ℝ)⁻¹ := by
  rw [← sum_filter_add_sum_filter_not ((Ioc 0 X).filter Nat.Prime) S, filter_filter, filter_filter]
  congr 2
  exact filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨hS x h, h⟩⟩

/-- Assembly lemma: a prime set of share at least `c ≤ 1` sieves the integers to density
`O((log X)^(-c))`. -/
theorem free_count_le {S : ℕ → Prop} (hS : ∀ ℓ, S ℓ → ℓ.Prime) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) {N₀ : ℕ}
    (share : ∀ N ≥ N₀, c * (Nat.count Nat.Prime N : ℝ) ≤ (Nat.count S N : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 3 ≤ X →
      ∑ n ∈ Ioc 0 X, ind S n ≤ C * X * Real.log X ^ (-c) := by
  set E : ℝ := Real.exp (1 + c * N₀ + (1 - c) * mertensC)
  refine ⟨(Real.log 4 + 5) * E, by positivity, fun X hX => ?_⟩
  have hX1 : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hlog : 0 < Real.log X := Real.log_pos hX1
  -- reciprocal sum over the primes outside `S`
  have all := sum_prime_inv_le (N := X) (by omega)
  have low := recip_lower hS hc0 share X
  have split := sum_prime_inv_split S hS X
  have hall0 : 0 ≤ ∑ p ∈ Ioc 0 X with p.Prime, (p : ℝ)⁻¹ :=
    sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have notS : ∑ p ∈ Ioc 0 X with p.Prime ∧ ¬ S p, (p : ℝ)⁻¹ ≤
      (1 - c) * (Real.log (Real.log X) + mertensC) + c * N₀ := by
    have : (1 - c) * ∑ p ∈ Ioc 0 X with p.Prime, (p : ℝ)⁻¹ ≤
        (1 - c) * (Real.log (Real.log X) + mertensC) :=
      mul_le_mul_of_nonneg_left all (by linarith)
    linarith
  -- Euler product bound
  have euler := sum_ind_div_le S X
  have hexp : Real.exp (1 + ∑ p ∈ Ioc 0 X with p.Prime ∧ ¬ S p, (p : ℝ)⁻¹) ≤
      E * Real.log X ^ (1 - c) := by
    rw [Real.rpow_def_of_pos hlog, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [notS]
  have hB : ∑ n ∈ Ioc 0 X, ind S n / n ≤ E * Real.log X ^ (1 - c) := euler.trans hexp
  have main := sum_ind_mul_log_le' S X
  have hK : 0 ≤ (Real.log 4 + 5) * (X : ℝ) := by positivity
  have step : (∑ n ∈ Ioc 0 X, ind S n) * Real.log X ≤
      (Real.log 4 + 5) * X * (E * Real.log X ^ (1 - c)) :=
    main.trans (mul_le_mul_of_nonneg_left hB hK)
  have hpow : Real.log X ^ (1 - c) = Real.log X ^ (-c) * Real.log X := by
    rw [show (1 - c) = -c + 1 by ring, Real.rpow_add hlog, Real.rpow_one]
  rw [hpow] at step
  have : (∑ n ∈ Ioc 0 X, ind S n) ≤ (Real.log 4 + 5) * X * (E * Real.log X ^ (-c)) := by
    have := le_of_mul_le_mul_right (a := Real.log X)
      (by linarith [step] : (∑ n ∈ Ioc 0 X, ind S n) * Real.log X ≤
        ((Real.log 4 + 5) * X * (E * Real.log X ^ (-c))) * Real.log X) hlog
    exact this
  calc (∑ n ∈ Ioc 0 X, ind S n) ≤ (Real.log 4 + 5) * X * (E * Real.log X ^ (-c)) := this
    _ = (Real.log 4 + 5) * E * X * Real.log X ^ (-c) := by ring

/-- Bad exponents below `K` inject into the `PellSeed p`-free integers up to `K`. -/
theorem count_bad_le_free (p K : ℕ) :
    (Nat.count (BadRelation p) K : ℝ) ≤ ∑ n ∈ Ioc 0 K, ind (PellSeed p) n := by
  have hsum : ∑ n ∈ Ioc 0 K, ind (PellSeed p) n =
      (((Ioc 0 K).filter (Free (PellSeed p))).card : ℝ) := by
    simp only [ind]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  rw [hsum, Nat.count_eq_card_filter_range]
  exact_mod_cast card_le_card_of_injOn (fun k => k - 2)
    (fun k hk => by
      simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hk ⊢
      obtain ⟨hkK, bad⟩ := hk
      have h3 := bad.1
      refine ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, by omega, fun ℓ seed => ?_⟩
      exact avoids_prime_seed bad (primeSeed_of_pellSeed seed))
    (fun a ha b hb hab => by
      simp only [coe_filter, mem_range, Set.mem_setOf_eq] at ha hb
      have := ha.2.1; have := hb.2.1
      simp only at hab; omega)

/-- Theorem 1.1 with a logarithmic rate: for each prime `p ≥ 11` there are `c > 0` and
`C` with `#{k < K : BadRelation p k} ≤ C K (log K)^(-c)` for all `K ≥ 3`. -/
theorem badRelation_rate {p : ℕ} (hp : p.Prime) (big : 11 ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ K : ℕ, 3 ≤ K →
      (Nat.count (BadRelation p) K : ℝ) ≤ C * K * Real.log K ^ (-c) := by
  obtain ⟨c, hc, N₀, share⟩ := pellSeedShare hp big
  set c' := min c 1
  have hc' : 0 < c' := lt_min hc one_pos
  have share' : ∀ N ≥ N₀, c' * (Nat.count Nat.Prime N : ℝ) ≤ (Nat.count (PellSeed p) N : ℝ) :=
    fun N hN => (mul_le_mul_of_nonneg_right (min_le_left c 1) (Nat.cast_nonneg _)).trans
      (share N hN)
  obtain ⟨C, -, bound⟩ := free_count_le (fun ℓ h => h.1) hc'.le (min_le_right c 1) share'
  exact ⟨c', hc', C, fun K hK => (count_bad_le_free p K).trans (bound K hK)⟩

end DyadicSign.Review
