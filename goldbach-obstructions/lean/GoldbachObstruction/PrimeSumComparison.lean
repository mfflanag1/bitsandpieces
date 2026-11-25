import GoldbachObstruction.Titchmarsh

/-!
# The explicit prime-sum comparison after Proposition 5.7

Reviewer module (2026-11-25), added in a private copy of `formal-obstruction/`.  No existing
definition is changed; everything is derived from `titchmarsh_shift` (Proposition 5.7 of the
manuscript, `prop:titchmarsh`) and `square_reflections_le`.

`budgeted_shift` in `Titchmarsh.lean` reaches the conclusion of Corollary `cor:titch` only after
assuming a lower estimate for the prime sum (`hmain`) and a size condition on the error (`herr`).
The statements here isolate what holds with no analytic hypothesis at all: the comparison of
`Σ_{a ∈ F} τ(N - a)` with the prime sum `Σ_{p < N} τ(N - p)` itself.

* `prime_sum_comparison_sharp`: shift `≥ δ·d + 2b - 3 - s` (exactly what Proposition 5.7 gives
  under the cost hypothesis; nothing is discarded);
* `prime_sum_comparison`: shift `≥ δ²·U - 3 - π(⌊√N⌋)` for every real `U` with `δ·U ≤ d(N)`;
* `prime_sum_comparison_literal`: the same with `P` written as `Nat.primesBelow N`, the size
  hypothesis written as `|F| = π(N)`, and the two divisor sums written out;
* `prime_sum_comparison_main_term`: for any reals `M, E` with `M - E ≤ Σ_{p < N} τ(N - p)`,
  `Σ_{a ∈ F} τ(N - a) ≥ M + δ²·U - 3 - π(⌊√N⌋) - E`.  This is `budgeted_shift` with the
  error budget left explicit.

In all four, `U` is an arbitrary real number: the singular series is not formalized, and the
manuscript's `U(N) = 𝔖(N) N / log² N` is one admissible value whenever `d(N) ≥ δ·U(N)`.
-/

namespace GoldbachObstruction.EditCost

open Finset

/-- **Sharp form.** Under the cost hypothesis of Corollary `cor:titch`, Proposition 5.7 gives
`Σ_F τ(N-a) - Σ_P τ(N-p) ≥ δ·d + 2b - 3 - s`, where `b` counts the prime pairs with both
endpoints deleted and `s` the insertions whose reflection is the square of a prime.
No sign condition on `δ` is needed. -/
theorem prime_sum_comparison_sharp {N : ℕ} {P F : Finset ℕ} (hN : N % 2 = 0)
    (hP : ∀ x, x ∈ P ↔ x < N ∧ x.Prime)
    (hF : ∀ x ∈ F, 0 < x ∧ x < N) (free : ∀ x ∈ F, N-x ∉ F) (size : F.card = P.card)
    {δ : ℝ}
    (hcost : ((∑ t ∈ (P \ F).filter (fun t => ¬ (N-t).Prime),
      (((N-t).divisors.card : ℤ) - 2) : ℤ) : ℝ) ≤ (2-δ)*d N) :
    δ * d N + 2 * b N (P \ F) - 3 - ((F \ P).filter (fun x => primeSquare (N-x))).card
      ≤ (divisorSum N F : ℝ) - (divisorSum N P : ℝ) := by
  have lb := titchmarsh_shift hN hP hF free size
  dsimp only at lb
  have realBound := (Int.cast_le (R:=ℝ)).mpr (ge_iff_le.mp lb)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
    at realBound
  linarith

/-- **The explicit prime-sum comparison.** Let `N` be even, `P` the primes below `N`, and
`F ⊆ [1, N)` pair-free at `N` with `|F| = |P|`.  If `δ ≥ 0`, `δ·U ≤ d(N)` and
`Σ_{t ∈ H'} (τ(N-t) - 2) ≤ (2-δ)·d(N)`, then
`Σ_{a ∈ F} τ(N-a) - Σ_{p ∈ P} τ(N-p) ≥ δ²·U - 3 - π(⌊√N⌋)`. -/
theorem prime_sum_comparison {N : ℕ} {P F : Finset ℕ} (hN : N % 2 = 0)
    (hP : ∀ x, x ∈ P ↔ x < N ∧ x.Prime)
    (hF : ∀ x ∈ F, 0 < x ∧ x < N) (free : ∀ x ∈ F, N-x ∉ F) (size : F.card = P.card)
    {δ U : ℝ} (hδ : 0 ≤ δ) (hd : δ*U ≤ d N)
    (hcost : ((∑ t ∈ (P \ F).filter (fun t => ¬ (N-t).Prime),
      (((N-t).divisors.card : ℤ) - 2) : ℤ) : ℝ) ≤ (2-δ)*d N) :
    δ^2*U - 3 - (N.sqrt.primeCounting : ℝ)
      ≤ (divisorSum N F : ℝ) - (divisorSum N P : ℝ) := by
  have sharp := prime_sum_comparison_sharp hN hP hF free size hcost
  have sq : (((F \ P).filter (fun x => primeSquare (N-x))).card : ℝ) ≤ N.sqrt.primeCounting :=
    Nat.cast_le.mpr (square_reflections_le (N:=N) (I:=F \ P)
      (fun x hx => (hF x (mem_sdiff.mp hx).1).2))
  have hb : (0:ℝ) ≤ b N (P \ F) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hd hδ
  have hsq : δ^2*U = δ*(δ*U) := by ring
  linarith

/-- For even `N`, a pair-free `F ⊆ [1, N)` with `|F| = π(N)` has `|F| = #{p < N prime}`.
(For `N ≠ 2` the two counts agree because `N` is not prime; for `N = 2` no such `F` exists.) -/
theorem card_eq_primesBelow_card {N : ℕ} {F : Finset ℕ} (hN : N % 2 = 0)
    (hF : ∀ x ∈ F, 0 < x ∧ x < N) (free : ∀ x ∈ F, N-x ∉ F)
    (size : F.card = N.primeCounting) : F.card = N.primesBelow.card := by
  by_cases h2 : N = 2
  · subst h2
    exfalso
    have hc : 0 < F.card := by rw [size]; decide
    obtain ⟨x, hx⟩ := card_pos.mp hc
    have hx1 : x = 1 := by have := hF x hx; omega
    subst hx1
    exact free 1 hx hx
  · have hnp : ¬ N.Prime := fun hp => h2 ((Nat.Prime.even_iff hp).mp (Nat.even_iff.mpr hN))
    rw [Nat.primesBelow_card_eq_primeCounting', size]
    show Nat.count Nat.Prime (N+1) = Nat.count Nat.Prime N
    rw [Nat.count_succ, if_neg hnp, add_zero]

/-- **The explicit prime-sum comparison, written out.** Let `N` be even and let
`F ⊆ [1, N)` be pair-free at `N` with `|F| = π(N)`.  Let `H' = {t < N prime : t ∉ F, N - t`
not prime`}`.  If `δ ≥ 0`, `δ·U ≤ d(N)` and `Σ_{t ∈ H'} (τ(N-t) - 2) ≤ (2-δ)·d(N)`, then
`Σ_{a ∈ F} τ(N-a) - Σ_{p < N prime} τ(N-p) ≥ δ²·U - 3 - π(⌊√N⌋)`. -/
theorem prime_sum_comparison_literal {N : ℕ} {F : Finset ℕ} (hN : N % 2 = 0)
    (hF : ∀ x ∈ F, 0 < x ∧ x < N) (free : ∀ x ∈ F, N-x ∉ F)
    (size : F.card = N.primeCounting)
    {δ U : ℝ} (hδ : 0 ≤ δ) (hd : δ*U ≤ d N)
    (hcost : ((∑ t ∈ (N.primesBelow \ F).filter (fun t => ¬ (N-t).Prime),
      (((N-t).divisors.card : ℤ) - 2) : ℤ) : ℝ) ≤ (2-δ)*d N) :
    δ^2*U - 3 - (N.sqrt.primeCounting : ℝ)
      ≤ (∑ a ∈ F, ((N-a).divisors.card : ℝ)) - ∑ p ∈ N.primesBelow, ((N-p).divisors.card : ℝ) := by
  have key := prime_sum_comparison (P := N.primesBelow) hN (fun x => Nat.mem_primesBelow) hF free
    (card_eq_primesBelow_card hN hF free size) hδ hd hcost
  simpa [divisorSum] using key

/-- **Main-term form.** If moreover `M - E ≤ Σ_{p < N} τ(N-p)` for some reals `M, E`, then
`Σ_{a ∈ F} τ(N-a) ≥ M + δ²·U - 3 - π(⌊√N⌋) - E`.  Corollary `cor:titch` is the case
`3 + π(⌊√N⌋) + E ≤ δ²·U/2` (that is `budgeted_shift`). -/
theorem prime_sum_comparison_main_term {N : ℕ} {P F : Finset ℕ} (hN : N % 2 = 0)
    (hP : ∀ x, x ∈ P ↔ x < N ∧ x.Prime)
    (hF : ∀ x ∈ F, 0 < x ∧ x < N) (free : ∀ x ∈ F, N-x ∉ F) (size : F.card = P.card)
    {δ U M E : ℝ} (hδ : 0 ≤ δ) (hd : δ*U ≤ d N)
    (hcost : ((∑ t ∈ (P \ F).filter (fun t => ¬ (N-t).Prime),
      (((N-t).divisors.card : ℤ) - 2) : ℤ) : ℝ) ≤ (2-δ)*d N)
    (hmain : M - E ≤ (divisorSum N P : ℝ)) :
    M + δ^2*U - 3 - (N.sqrt.primeCounting : ℝ) - E ≤ (divisorSum N F : ℝ) := by
  have key := prime_sum_comparison hN hP hF free size hδ hd hcost
  linarith

end GoldbachObstruction.EditCost
