import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsCases

/-!
# Lemma L40: `push_identity`

Group: quotient. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Applying the quotient map `π` (coefficients `coef`) to the dual identity: `∑_T λ_T π(1_T) = β c`
when `π` kills `1_S` and `w` and sends `1_N` to `c`.

**Proof hint.** `∑ T, lam T * ∑ j ∈ T, coef r j = ∑ j, coef r j * ∑ T, lam T * ind T j` (`Finset.mul_sum`,
`Finset.sum_comm`, `ind`, `Finset.sum_ite_mem`/`Finset.sum_filter`). Substitute `∑ T, lam T *
ind T j = β - μ ind S j - wt j` from `hβ j`, distribute (`Finset.sum_sub_distrib`, `mul_sub`),
and use `∑ j, coef r j * ind S j = ∑ j ∈ S, coef r j = 0`, `hwt r`, `hN r`. -/
theorem push_identity {n : ℕ} {S : Finset (Fin n)} {μ β : ℝ} {lam : Finset (Fin n) → ℝ}
    {wt : Fin n → ℝ} (hβ : ∀ j, μ * ind S j + ∑ T, lam T * ind T j + wt j = β)
    (coef : Fin 3 → Fin n → ℤ) (c : Fin 3 → ℤ)
    (h1S : ∀ r, ∑ j ∈ S, (coef r j : ℝ) = 0) (hwt : ∀ r, ∑ j, (coef r j : ℝ) * wt j = 0)
    (hN : ∀ r, ∑ j, (coef r j : ℝ) = c r) :
    ∀ r, ∑ T, lam T * ∑ j ∈ T, (coef r j : ℝ) = β * c r := by
  intro r
  have hsub : ∀ T : Finset (Fin n), ∑ j ∈ T, (coef r j : ℝ) = ∑ j, (coef r j : ℝ) * ind T j := by
    intro T
    simp only [ind, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hS : ∑ j, (coef r j : ℝ) * ind S j = 0 := by
    rw [← hsub S]
    exact h1S r
  have e : ∀ j, (coef r j : ℝ) * (β - μ * ind S j - wt j)
      = β * (coef r j : ℝ) - μ * ((coef r j : ℝ) * ind S j) - (coef r j : ℝ) * wt j := fun j => by ring
  calc ∑ T, lam T * ∑ j ∈ T, (coef r j : ℝ)
      = ∑ T, lam T * ∑ j, (coef r j : ℝ) * ind T j :=
        Finset.sum_congr rfl fun T _ => by rw [hsub T]
    _ = ∑ j, (coef r j : ℝ) * ∑ T, lam T * ind T j := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun T _ => by ring
    _ = ∑ j, (coef r j : ℝ) * (β - μ * ind S j - wt j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have := hβ j
        congr 1
        linarith
    _ = ∑ j, (β * (coef r j : ℝ) - μ * ((coef r j : ℝ) * ind S j) - (coef r j : ℝ) * wt j) :=
        Finset.sum_congr rfl fun j _ => e j
    _ = β * c r := by
        have h1 : ∑ j, β * (coef r j : ℝ) = β * ∑ j, (coef r j : ℝ) := by rw [Finset.mul_sum]
        have h2 : ∑ j, μ * ((coef r j : ℝ) * ind S j) = μ * ∑ j, (coef r j : ℝ) * ind S j := by
          rw [Finset.mul_sum]
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2, hS, hwt r, hN r]
        ring

end CarrierSkel
