import CarrierThreshold.CarrierSkel.DefsCommon

/-!
# Lemma L59: `cert_cost_lb`

Group: cases. Difficulty guess: easy. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Cost bound from one heavy carrier coalition (note.md l. 100: `s(35)+s(136)+2s(456) ≥ 2 s(456) ≥
2γ`).

**Proof hint.** `γ μ ≤ lam T₀ * s T₀` (`mul_le_mul`, commutativity) and `lam T₀ * s T₀ ≤ ∑ T, lam T * s T`
(`Finset.single_le_sum` with nonnegative terms). -/
theorem cert_cost_lb {n : ℕ} {s : Finset (Fin n) → ℝ} {γ μ : ℝ} {lam : Finset (Fin n) → ℝ}
    (hs : ∀ T, 0 ≤ s T) (hlam : ∀ T, 0 ≤ lam T) (hμ : 0 ≤ μ) (T₀ : Finset (Fin n))
    (hT : μ ≤ lam T₀) (hγ : γ ≤ s T₀) (hγ0 : 0 ≤ γ) : γ * μ ≤ ∑ T, lam T * s T := by
  have h1 : γ * μ ≤ s T₀ * lam T₀ := mul_le_mul hγ hT hμ (hs T₀)
  have h2 : lam T₀ * s T₀ ≤ ∑ T, lam T * s T :=
    Finset.single_le_sum (f := fun T => lam T * s T)
      (fun T _ => mul_nonneg (hlam T) (hs T)) (Finset.mem_univ T₀)
  have h3 := mul_comm (s T₀) (lam T₀)
  linarith

end CarrierSkel
