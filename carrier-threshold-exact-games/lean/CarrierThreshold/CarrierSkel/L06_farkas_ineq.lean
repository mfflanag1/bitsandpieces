import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.L05_farkas_cone

/-!
# Lemma L06: `farkas_ineq`

Group: farkas. Difficulty guess: hard. Uses: `farkas_cone` (L05_farkas_cone).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Farkas' lemma for a finite system of affine inequalities `b_k ≤ ∑_i A_{k i} x_i`: infeasibility
has a nonnegative certificate.

**Proof hint.** Homogenise on `Option ι` (extra coordinate `none` for the scale `τ`) with generators indexed by
`Option κ`: `A' (some k) (some i) = A k i`, `A' (some k) none = -b k`, `A' none j = if j = none
then 1 else 0`, and target `b' j = if j = none then -1 else 0`. Apply `farkas_cone A' b'` by
cases on `b' ∈ coneOf A'`. If `b' = ∑ c' A'`: the `some i` coordinates give `∑ k, c' (some k) *
A k i = 0` and the `none` coordinate gives `∑ c' (some k) * b k = 1 + c' none > 0`
(`Fintype.sum_option`); take `c k = c' (some k)`. Otherwise `farkas_cone` gives `y`: the `none`
generator gives `0 ≤ y none`, the target gives `-y none < 0`; then `x i = y (some i) / y none`
satisfies every inequality, contradicting `h`. -/
theorem farkas_ineq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : κ → ι → ℝ) (b : κ → ℝ)
    (h : ¬ ∃ x : ι → ℝ, ∀ k, b k ≤ ∑ i, A k i * x i) :
    ∃ c : κ → ℝ, (∀ k, 0 ≤ c k) ∧ (∀ i, ∑ k, c k * A k i = 0) ∧ 0 < ∑ k, c k * b k := by
  classical
  let A' : Option κ → Option ι → ℝ := fun g j => match g, j with
    | some k, some i => A k i
    | some k, none => -b k
    | none, none => 1
    | none, some _ => 0
  let b' : Option ι → ℝ := fun j => match j with
    | none => -1
    | some _ => 0
  by_cases hm : b' ∈ coneOf A'
  · obtain ⟨c', hc', hb'⟩ := hm
    refine ⟨fun k => c' (some k), fun k => hc' _, fun i => ?_, ?_⟩
    · simpa [A', b', Fintype.sum_option] using hb' (some i)
    · have h := hb' none
      simp [A', b', Fintype.sum_option, mul_neg, Finset.sum_neg_distrib] at h
      show 0 < ∑ k, c' (some k) * b k
      linarith [hc' none]
  · obtain ⟨y, hy0, hyb⟩ := farkas_cone A' b' hm
    have hpos : 0 < y none := by
      simp [Fintype.sum_option, b'] at hyb
      linarith
    exfalso
    refine h ⟨fun i => y (some i) / y none, fun k => ?_⟩
    have hk := hy0 (some k)
    simp [Fintype.sum_option, A'] at hk
    have e : ∑ i, A k i * (y (some i) / y none) = (∑ i, A k i * y (some i)) / y none := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, le_div_iff₀ hpos]
    linarith

end CarrierSkel
