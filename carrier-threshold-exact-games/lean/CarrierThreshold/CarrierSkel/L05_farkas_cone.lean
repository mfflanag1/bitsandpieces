import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.L04_cone_closed

/-!
# Lemma L05: `farkas_cone`

Group: farkas. Difficulty guess: hard. Uses: `cone_closed` (L04_cone_closed).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Farkas' lemma (cone form), from Mathlib's `ProperCone.hyperplane_separation_point`.

**Proof hint.** Build `C : ProperCone ℝ (ι → ℝ)` (= `ClosedSubmodule ℝ≥0 (ι → ℝ)`) with carrier `coneOf A`:
first a `Submodule ℝ≥0 (ι → ℝ)` (`zero_mem'`: `c = 0`; `add_mem'`: `c + c'`; `smul_mem' r`: `(r
: ℝ) • c`, `NNReal.coe_nonneg`), then `ClosedSubmodule.mk _ (cone_closed A)`.
`ProperCone.hyperplane_separation_point C hb` gives `f : StrongDual ℝ (ι → ℝ)` with `f ≥ 0` on
`C` and `f b < 0`. Put `y i = f (Pi.single i 1)`. For every `x`, `f x = ∑ i, x i * y i` (write
`x = ∑ i, x i • Pi.single i 1` via `Finset.univ_sum_single`, then `map_sum`, `map_smul`). Each
row `A k` lies in `C` (take `c = Pi.single k 1`, `Finset.sum_pi_single'`). -/
theorem farkas_cone {ι κ : Type*} [Fintype ι] [Fintype κ] (A : κ → ι → ℝ) (b : ι → ℝ)
    (hb : b ∉ coneOf A) :
    ∃ y : ι → ℝ, (∀ k, 0 ≤ ∑ i, A k i * y i) ∧ ∑ i, b i * y i < 0 := by
  classical
  let S : Submodule NNReal (ι → ℝ) :=
    { carrier := coneOf A
      add_mem' := by
        rintro _ _ ⟨c, hc, hb⟩ ⟨c', hc', hb'⟩
        exact ⟨fun k => c k + c' k, fun k => add_nonneg (hc k) (hc' k),
          fun i => by simp [add_mul, Finset.sum_add_distrib, hb, hb']⟩
      zero_mem' := ⟨fun _ => 0, fun _ => le_refl _, fun i => by simp⟩
      smul_mem' := by
        rintro r _ ⟨c, hc, hb⟩
        exact ⟨fun k => (r : ℝ) * c k, fun k => mul_nonneg r.2 (hc k),
          fun i => by
            simp only [Pi.smul_apply, NNReal.smul_def, smul_eq_mul]
            rw [← hb i, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring⟩ }
  let C : ProperCone ℝ (ι → ℝ) := { toSubmodule := S, isClosed' := cone_closed A }
  have hbC : b ∉ C := hb
  obtain ⟨f, hf0, hfb⟩ := ProperCone.hyperplane_separation_point C hbC
  have hf_eq : ∀ x : ι → ℝ, f x = ∑ i, x i * f (Pi.single i 1) := by
    intro x
    have hx : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have : f x = f (∑ i, x i • Pi.single i (1 : ℝ)) := congrArg f hx
    rw [this, map_sum]
    simp [map_smul, smul_eq_mul]
  refine ⟨fun i => f (Pi.single i 1), ?_, ?_⟩
  · intro k
    have hmem : A k ∈ C := by
      refine ⟨Pi.single k 1, fun k' => ?_, fun i => ?_⟩
      · by_cases h : k' = k <;> simp [h]
      · simp [Pi.single_apply]
    have h0 := hf0 (A k) hmem
    rw [hf_eq] at h0
    exact h0
  · rw [← hf_eq b]
    exact hfb

end CarrierSkel
