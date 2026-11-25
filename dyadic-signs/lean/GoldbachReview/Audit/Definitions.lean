import GoldbachFormal.Dyadic.PrimeClassification

/-!
# Reviewer audit lemmas for the definitions in the classification (2026-11-25)

These lemmas do not extend the mathematics. They check, in Lean, three readings of
the headline statement `DyadicSign.PrimeRotation.classification` that the
manuscript relies on:

* `fitsModel_iff`: `FitsModel h` says exactly that `h` is `1` on all odd inputs or
  `χ₈` on all odd inputs.
* `not_density_zero_iff_frequently`, `not_density_zero_iff_limsup_pos`: for a set
  of naturals, "does not have natural density zero" is the same as "positive
  upper density".
* `admissible_iff`: under `OddSign h`, `Admissible k h` is the reflection identity
  of the manuscript.
-/

open Filter
open scoped Topology Classical

namespace DyadicSign.Review

/-- `FitsModel h` holds exactly when `h` is `1` on every odd input or `χ₈` on every
odd input. -/
theorem fitsModel_iff (h : ℕ → ℤ) :
    FitsModel h ↔ (∀ n, Odd n → h n = 1) ∨ (∀ n, Odd n → h n = chi8 n) := by
  unfold FitsModel signModel
  constructor
  · intro fits
    by_cases h3 : h 3 = 1
    · left; intro n hn; simpa [h3] using fits n hn
    · right; intro n hn; simpa [h3] using fits n hn
  · rintro (all | all) n hn
    · have h3 : h 3 = 1 := all 3 (by decide)
      simp [h3, all n hn]
    · have h3 : h 3 ≠ 1 := by rw [all 3 (by decide), chi8_eq]; decide
      simp [h3, all n hn]

/-- Under `OddSign h`, admissibility at `2 ^ k` is the reflection identity alone. -/
theorem admissible_iff {h : ℕ → ℤ} (H : OddSign h) (k : ℕ) :
    Admissible k h ↔ ∀ v, Odd v → v < 2 ^ k → h v = h (2 ^ k - v) :=
  ⟨fun A => A.refl, fun r => ⟨H, r⟩⟩

private theorem proportion_nonneg (P : ℕ → Prop) (N : ℕ) : 0 ≤ (Nat.count P N : ℝ) / N := by
  positivity

private theorem proportion_le_one (P : ℕ → Prop) (N : ℕ) : (Nat.count P N : ℝ) / N ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [div_le_one (by exact_mod_cast hN)]
    exact_mod_cast Nat.count_le P (n := N)

/-- Failing to have natural density zero is the same as positive upper density:
some fixed `ε > 0` is reached by the proportion below `N` for arbitrarily large `N`. -/
theorem not_density_zero_iff_frequently (P : ℕ → Prop) :
    ¬ HasNaturalDensity P 0 ↔
      ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ N : ℕ in atTop, ε ≤ (Nat.count P N : ℝ) / N := by
  unfold HasNaturalDensity
  rw [Metric.tendsto_atTop]
  push Not
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, hε, frequently_atTop.mpr fun a => ?_⟩
    obtain ⟨N, hN, hd⟩ := h a
    refine ⟨N, hN, ?_⟩
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (proportion_nonneg P N)] at hd
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, hε, fun a => ?_⟩
    obtain ⟨N, hN, hd⟩ := frequently_atTop.mp h a
    exact ⟨N, hN, by rwa [Real.dist_eq, sub_zero, abs_of_nonneg (proportion_nonneg P N)]⟩

/-- The same statement with the upper density written as a `limsup`. -/
theorem not_density_zero_iff_limsup_pos (P : ℕ → Prop) :
    ¬ HasNaturalDensity P 0 ↔
      0 < limsup (fun N : ℕ => (Nat.count P N : ℝ) / N) atTop := by
  have bdd : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => (Nat.count P N : ℝ) / N) :=
    isBoundedUnder_of ⟨1, proportion_le_one P⟩
  have cobdd : IsCoboundedUnder (· ≤ ·) atTop (fun N : ℕ => (Nat.count P N : ℝ) / N) :=
    (isBoundedUnder_of ⟨0, proportion_nonneg P⟩ :
      IsBoundedUnder (· ≥ ·) atTop (fun N : ℕ => (Nat.count P N : ℝ) / N)).isCoboundedUnder_le
  rw [not_density_zero_iff_frequently]
  constructor
  · rintro ⟨ε, hε, h⟩
    exact lt_of_lt_of_le hε (le_limsup_of_frequently_le h bdd)
  · intro pos
    refine ⟨_, half_pos pos, ?_⟩
    exact (frequently_lt_of_lt_limsup cobdd (half_lt_self pos)).mono fun _ h => h.le

/-- The headline classification restated with every definition unfolded to the
manuscript's wording: for a completely multiplicative `±1` function on the odd
naturals, the exponents `k ≥ 3` with `h v = h (2 ^ k - v)` for all odd `v < 2 ^ k`
have positive upper density if and only if `h` is `1` or `χ₈` on the odd naturals. -/
theorem classification_unfolded {h : ℕ → ℤ} (H : OddSign h) :
    (0 < limsup (fun N : ℕ => (Nat.count
        (fun k => 3 ≤ k ∧ ∀ v, Odd v → v < 2 ^ k → h v = h (2 ^ k - v)) N : ℝ) / N) atTop) ↔
      (∀ n, Odd n → h n = 1) ∨ (∀ n, Odd n → h n = chi8 n) := by
  have key : (fun N : ℕ => (Nat.count
        (fun k => 3 ≤ k ∧ ∀ v, Odd v → v < 2 ^ k → h v = h (2 ^ k - v)) N : ℝ) / N) =
      (fun N : ℕ => (@Nat.count (fun k => 3 ≤ k ∧ Admissible k h)
        (fun _ => Classical.propDecidable _) N : ℝ) / N) := by
    funext N
    congr 2
    simp only [Nat.count_eq_card_filter_range]
    congr 1
    ext k
    simp only [Finset.mem_filter, admissible_iff H]
  rw [key, ← not_density_zero_iff_limsup_pos, PrimeRotation.classification H, fitsModel_iff]

end DyadicSign.Review
