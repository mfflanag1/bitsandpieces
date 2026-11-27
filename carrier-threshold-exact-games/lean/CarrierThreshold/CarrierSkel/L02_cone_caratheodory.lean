import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.L01_exists_shrink

/-!
# Lemma L02: `cone_caratheodory`

Group: farkas. Difficulty guess: hard. Uses: `exists_shrink` (L01_exists_shrink).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Conic Carathéodory: a point of a finitely generated cone is a nonnegative combination of
generators whose active generators are linearly independent.

**Proof hint.** Strong induction on `m = (univ.filter fun k => c k ≠ 0).card`: `induction h : (univ.filter fun k
=> c k ≠ 0).card using Nat.strong_induction_on generalizing c`. If the conclusion's independence
clause holds for `c`, take `c' = c`. Otherwise `push_neg` gives `y` supported in `supp c` with
`∑ y A = 0` and some `y k₀ ≠ 0`. Let `v = y` if some entry of `y` is negative, else `v = -y`
(then `-y k₀ < 0`). `exists_shrink c v` gives `t`; put `c₁ = c + t • v`: it is `≥ 0`, has the
same sums (`∑ k, (c k + t * v k) * A k i = ∑ c A + t * ∑ v A`, `Finset.sum_add_distrib`,
`Finset.mul_sum`), and smaller support, so the induction hypothesis applies to `c₁`. -/
theorem cone_caratheodory {ι κ : Type*} [Fintype ι] [Fintype κ] (A : κ → ι → ℝ) (c : κ → ℝ)
    (hc : ∀ k, 0 ≤ c k) :
    ∃ c' : κ → ℝ, (∀ k, 0 ≤ c' k) ∧ (∀ i, ∑ k, c' k * A k i = ∑ k, c k * A k i) ∧
      ∀ y : κ → ℝ, (∀ k, c' k = 0 → y k = 0) → (∀ i, ∑ k, y k * A k i = 0) → ∀ k, y k = 0 := by
  classical
  suffices H : ∀ n : ℕ, ∀ c : κ → ℝ, (∀ k, 0 ≤ c k) →
      (univ.filter fun k => c k ≠ 0).card = n →
      ∃ c' : κ → ℝ, (∀ k, 0 ≤ c' k) ∧ (∀ i, ∑ k, c' k * A k i = ∑ k, c k * A k i) ∧
        ∀ y : κ → ℝ, (∀ k, c' k = 0 → y k = 0) → (∀ i, ∑ k, y k * A k i = 0) → ∀ k, y k = 0 from
    H _ c hc rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hc hn
    by_cases h : ∀ y : κ → ℝ, (∀ k, c k = 0 → y k = 0) → (∀ i, ∑ k, y k * A k i = 0) → ∀ k, y k = 0
    · exact ⟨c, hc, fun i => rfl, h⟩
    · push_neg at h
      obtain ⟨y, hy_supp, hy_sum, k₀, hk₀⟩ := h
      obtain ⟨v, hv_supp, hv_sum, hneg⟩ : ∃ v : κ → ℝ, (∀ k, c k = 0 → v k = 0) ∧
          (∀ i, ∑ k, v k * A k i = 0) ∧ ∃ k, v k < 0 := by
        by_cases hneg' : ∃ k, y k < 0
        · exact ⟨y, hy_supp, hy_sum, hneg'⟩
        · push_neg at hneg'
          refine ⟨fun k => -y k, fun k hk => by simp [hy_supp k hk], fun i => ?_, ?_⟩
          · simp only [neg_mul, Finset.sum_neg_distrib, hy_sum i, neg_zero]
          · refine ⟨k₀, ?_⟩
            have : 0 < y k₀ := lt_of_le_of_ne (hneg' k₀) (Ne.symm hk₀)
            show -y k₀ < 0
            linarith
      obtain ⟨t, ht0, hnonneg, hcard⟩ := exists_shrink c v hc hv_supp hneg
      have hsum : ∀ i, ∑ k, (c k + t * v k) * A k i = ∑ k, c k * A k i := by
        intro i
        have hexp : ∀ k, (c k + t * v k) * A k i = c k * A k i + t * (v k * A k i) :=
          fun k => by ring
        simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum i, mul_zero, add_zero]
      obtain ⟨c', h0, hs, hind⟩ :=
        ih _ (hcard.trans_eq hn) (fun k => c k + t * v k) hnonneg rfl
      exact ⟨c', h0, fun i => (hs i).trans (hsum i), hind⟩

end CarrierSkel
