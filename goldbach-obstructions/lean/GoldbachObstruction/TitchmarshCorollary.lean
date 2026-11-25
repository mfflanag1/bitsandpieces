import GoldbachObstruction.PrimeSumComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Corollary `cor:titch`, conditional on Input ABL

Reviewer module (2026-11-26), added in a private copy of `formal-obstruction/`.  No existing
definition is changed.  The finite step is `budgeted_shift` (`Titchmarsh.lean`); this file
proves the remaining elementary asymptotic step, `3 + π(⌊√N⌋) + E(N) ≤ δ²·U(N)/2` for large `N`.

Encoding of the analytic inputs (both are hypotheses, nothing analytic is proved):
* Input ABL (`in:ABL`): for some real `A > 2` and constant `C`, for all large even `N`,
  `|Σ_{p<N} τ(N-p) - M(N)| ≤ C·N/(log N)^A`.  Here `M : ℕ → ℝ` is arbitrary (the explicit main
  term is not formalized).  Only the lower half of the bound is used.
* `U(N) = 𝔖(N)·N/log² N` with `𝔖(N) ≥ 1` is encoded only through
  `N / (log N)^2 ≤ U(N)` for large `N`; `U : ℕ → ℝ` is otherwise arbitrary.
-/

namespace GoldbachObstruction.EditCost

open Finset Filter Asymptotics Real

/-- `4 + √x + C·x/(log x)^A ≤ c·x/(log x)^2` for large real `x`, when `c > 0` and `A > 2`. -/
theorem eventually_budget_real {c C A : ℝ} (hc : 0 < c) (hA : 2 < A) :
    ∀ᶠ x : ℝ in atTop, 4 + √x + C * x / log x ^ A ≤ c * (x / log x ^ 2) := by
  have h1 : (fun x : ℝ => 4 * log x ^ (2:ℝ)) =o[atTop] (fun x => x) := by
    have := (isLittleO_log_rpow_rpow_atTop 2 one_pos).const_mul_left 4
    simpa using this
  have h2 : (fun x : ℝ => √x * log x ^ (2:ℝ)) =o[atTop] (fun x => x) := by
    have := (isBigO_refl (fun x : ℝ => √x) atTop).mul_isLittleO
      (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2))
    refine this.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [← sqrt_eq_rpow]
    exact mul_self_sqrt hx
  have h3 : (fun x : ℝ => C * x * log x ^ (2 - A)) =o[atTop] (fun x => x) := by
    have ht : Tendsto (fun x : ℝ => log x ^ (2 - A)) atTop (nhds 0) := by
      have := (tendsto_rpow_neg_atTop (by linarith : 0 < A - 2)).comp tendsto_log_atTop
      refine this.congr' (Eventually.of_forall fun x => ?_)
      simp only [Function.comp, neg_sub]
    have ho : (fun x : ℝ => log x ^ (2 - A)) =o[atTop] (fun _ => (1:ℝ)) :=
      (isLittleO_one_iff ℝ).mpr ht
    have := (isBigO_const_mul_self C (fun x : ℝ => x) atTop).mul_isLittleO ho
    simpa using this
  have hsum := ((h1.add h2).add h3).bound hc
  filter_upwards [hsum, eventually_gt_atTop 1] with x hx hx1
  have hl : 0 < log x := log_pos hx1
  have hx0 : 0 < x := by linarith
  have e2 : log x ^ (2:ℝ) = log x ^ 2 := by norm_cast
  have e3 : log x ^ (2 - A) = log x ^ 2 / log x ^ A := by
    rw [rpow_sub hl, e2]
  rw [e2, e3] at hx
  have hL2 : 0 < log x ^ 2 := by positivity
  have hLA : 0 < log x ^ A := rpow_pos_of_pos hl A
  have hlhs : 4 * log x ^ 2 + √x * log x ^ 2 + C * x * (log x ^ 2 / log x ^ A)
      = (4 + √x + C * x / log x ^ A) * log x ^ 2 := by
    field_simp
  rw [hlhs, norm_of_nonneg hx0.le] at hx
  have hx' := (le_abs_self _).trans hx
  rw [mul_div_assoc', le_div_iff₀ hL2]
  exact hx'

/-- `π(n) ≤ n + 1` (crude; enough here). -/
theorem primeCounting_le_succ (n : ℕ) : n.primeCounting ≤ n + 1 :=
  Nat.count_le _

/-- The elementary step of Corollary `cor:titch`: for `δ > 0`, `A > 2` and `U(N) ≥ N/log² N`
eventually, `3 + π(⌊√N⌋) + C·N/(log N)^A ≤ δ²·U(N)/2` for all large `N`. -/
theorem eventually_titch_budget {δ C A : ℝ} (hδ : 0 < δ) (hA : 2 < A) {U : ℕ → ℝ}
    (hU : ∀ᶠ N : ℕ in atTop, (N : ℝ) / log N ^ 2 ≤ U N) :
    ∀ᶠ N : ℕ in atTop,
      3 + (N.sqrt.primeCounting : ℝ) + C * N / log N ^ A ≤ δ^2 * U N / 2 := by
  have hc : 0 < δ^2 / 2 := by positivity
  have hr := (eventually_budget_real (C := C) hc hA).natCast_atTop
  filter_upwards [hr, hU] with N hN hUN
  have hpi : (N.sqrt.primeCounting : ℝ) ≤ √(N : ℝ) + 1 := by
    have h1 : (N.sqrt.primeCounting : ℝ) ≤ (N.sqrt : ℝ) + 1 := by
      exact_mod_cast primeCounting_le_succ N.sqrt
    linarith [Real.nat_sqrt_le_real_sqrt (a := N)]
  have hmul := mul_le_mul_of_nonneg_left hUN hc.le
  have e : δ^2 * U N / 2 = δ^2 / 2 * U N := by ring
  rw [e]
  linarith

/-- **Corollary `cor:titch`, assuming Input ABL.**  Let `δ > 0`.  Assume
* (Input ABL, with one exponent `A > 2` and constant `C`) for all large even `N`,
  `|Σ_{p<N} τ(N-p) - M(N)| ≤ C·N/(log N)^A`;
* `U(N) ≥ N/(log N)^2` for all large `N` (true for `U = 𝔖(N)·N/log² N` since `𝔖(N) ≥ 1`).

Then for all large even `N` and every `F ⊆ [1, N)` pair-free at `N` with `|F| = π(N)`,
`d(N) ≥ δ·U(N)` and `Σ_{t ∈ H'} (τ(N-t) - 2) ≤ (2-δ)·d(N)`, where
`H' = {t < N prime : t ∉ F, N-t not prime}`, one has
`Σ_{a ∈ F} τ(N-a) ≥ M(N) + δ²·U(N)/2`. -/
theorem titchmarsh_corollary {δ A C : ℝ} (hδ : 0 < δ) (hA : 2 < A) {M U : ℕ → ℝ}
    (hABL : ∀ᶠ N : ℕ in atTop, N % 2 = 0 →
      |(∑ p ∈ N.primesBelow, ((N-p).divisors.card : ℝ)) - M N| ≤ C * N / log N ^ A)
    (hU : ∀ᶠ N : ℕ in atTop, (N : ℝ) / log N ^ 2 ≤ U N) :
    ∀ᶠ N : ℕ in atTop, N % 2 = 0 → ∀ F : Finset ℕ,
      (∀ x ∈ F, 0 < x ∧ x < N) → (∀ x ∈ F, N - x ∉ F) → F.card = N.primeCounting →
      δ * U N ≤ d N →
      ((∑ t ∈ (N.primesBelow \ F).filter (fun t => ¬ (N-t).Prime),
        (((N-t).divisors.card : ℤ) - 2) : ℤ) : ℝ) ≤ (2-δ) * d N →
      M N + δ^2 * U N / 2 ≤ ∑ a ∈ F, ((N-a).divisors.card : ℝ) := by
  filter_upwards [hABL, eventually_titch_budget (C := C) hδ hA hU] with N hN hbud
  intro hev F hF free size hd hcost
  have hmain : M N - C * N / log N ^ A ≤ (divisorSum N N.primesBelow : ℝ) := by
    have h := neg_abs_le ((∑ p ∈ N.primesBelow, ((N-p).divisors.card : ℝ)) - M N)
    have h2 := hN hev
    simp only [divisorSum, Int.cast_sum, Int.cast_natCast]
    linarith
  have key := budgeted_shift (P := N.primesBelow) hev (fun x => Nat.mem_primesBelow) hF free
    (card_eq_primesBelow_card hev hF free size) hδ.le hd hcost hmain hbud
  simpa [divisorSum] using key

end GoldbachObstruction.EditCost
