import CarrierThreshold.CarrierSkel.DefsCommon

/-!
# Lemma L01: `exists_shrink`

Group: farkas. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Support-reduction step (used for Carathéodory and for vertex reduction of η-duals, note.md Lemma
5, l. 92–94): moving from `x ≥ 0` along a direction `v` supported in `supp x` with a negative
entry, until a coordinate first hits zero, keeps `x ≥ 0` and strictly shrinks the support.

**Proof hint.** Let `N = univ.filter (fun k => v k < 0)` (nonempty by `hneg`). Take `k₀ ∈ N` minimising `x k /
(-v k)` (`Finset.exists_min_image`) and `t = x k₀ / (-v k₀)`; `t ≥ 0` (`div_nonneg`). For `v k ≥
0` the new coordinate is a sum of nonnegatives; for `v k < 0` use `t ≤ x k / (-v k)` and
`le_div_iff₀` (with `-v k > 0`). The new coordinate at `k₀` is `0` (`field_simp`). For the card:
the new filter is a subset of the old one (if `x k = 0` then `v k = 0` by `hv`, so the new value
is `0`), and `k₀` is in the old filter (`x k₀ ≠ 0`, since otherwise `v k₀ = 0`) but not the new;
conclude with `Finset.card_lt_card` and `Finset.ssubset_iff_of_subset`. -/
theorem exists_shrink {ι : Type*} [Fintype ι] (x v : ι → ℝ) (hx : ∀ k, 0 ≤ x k)
    (hv : ∀ k, x k = 0 → v k = 0) (hneg : ∃ k, v k < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ k, 0 ≤ x k + t * v k) ∧
      (univ.filter fun k => x k + t * v k ≠ 0).card < (univ.filter fun k => x k ≠ 0).card := by
  classical
  have hN : (univ.filter fun k => v k < 0).Nonempty := by
    obtain ⟨k, hk⟩ := hneg
    exact ⟨k, by simp [hk]⟩
  obtain ⟨k0, hk0mem, hmin⟩ := Finset.exists_min_image _ (fun k => x k / (-v k)) hN
  have hk0 : v k0 < 0 := by simpa using hk0mem
  have hnegk0 : 0 < -v k0 := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = x k0 / (-v k0) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (hx k0) hnegk0.le
  have htv : t * (-v k0) = x k0 := by rw [ht]; exact div_mul_cancel₀ _ hnegk0.ne'
  have htv' : t * v k0 = -x k0 := by
    have : t * v k0 = -(t * (-v k0)) := by ring
    linarith
  refine ⟨t, ht0, ?_, ?_⟩
  · intro k
    by_cases hvk : 0 ≤ v k
    · have h1 := mul_nonneg ht0 hvk
      have h2 := hx k
      linarith
    · push_neg at hvk
      have hkN : k ∈ univ.filter (fun k => v k < 0) := by simp [hvk]
      have h1 : x k0 / (-v k0) ≤ x k / (-v k) := hmin k hkN
      have hpos : 0 < -v k := by linarith
      rw [← ht, le_div_iff₀ hpos] at h1
      have : t * v k = -(t * (-v k)) := by ring
      linarith
  · have hsub : (univ.filter fun k => x k + t * v k ≠ 0) ⊆ (univ.filter fun k => x k ≠ 0) := by
      intro k hk
      simp only [mem_filter, mem_univ, true_and, ne_eq] at hk ⊢
      intro hxk
      apply hk
      simp [hxk, hv k hxk]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset hsub]
    refine ⟨k0, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, ne_eq]
      intro hxk0
      have := hv k0 hxk0
      linarith
    · simp only [mem_filter, mem_univ, true_and, ne_eq, not_not]
      linarith

end CarrierSkel
