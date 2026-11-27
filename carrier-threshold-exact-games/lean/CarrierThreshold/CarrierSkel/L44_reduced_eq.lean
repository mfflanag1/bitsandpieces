import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsCases

/-!
# Lemma L44: `reduced_eq`

Group: quotient. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- The reduced weights balance `c` (normalized dual identity in quotient coordinates).

**Proof hint.** `∑ a ∈ selOf, zetaOf a * vec a r = ∑ a ∈ selOf, ∑ T ∈ supp with idx T = a, lam T / β * vec (idx
T) r` (`Finset.sum_mul`, rewrite `a = idx T` inside the fibre) `= ∑ T ∈ suppOf lam, lam T / β *
vec (idx T) r` (`Finset.sum_fiberwise_of_maps_to` with `Finset.mem_image_of_mem`). With `hvec`
this is `(1/β) ∑ T, lam T * π(1_T)_r` (terms off the support are `0`: `Finset.sum_filter`/
`Finset.sum_subset`) `= c r` by `hEq` (`field_simp`). -/
theorem reduced_eq {n L : ℕ} {lam : Finset (Fin n) → ℝ} {β : ℝ} (hβ : β ≠ 0)
    (coef : Fin 3 → Fin n → ℤ) (vec : Fin L → Fin 3 → ℤ) (idx : Finset (Fin n) → Fin L)
    (hvec : VecProp vec idx coef) (c : Fin 3 → ℤ)
    (hEq : ∀ r, ∑ T, lam T * ∑ j ∈ T, (coef r j : ℝ) = β * c r) :
    ∀ r, ∑ a ∈ selOf idx lam, zetaOf idx lam β a * (vec a r : ℝ) = c r := by
  intro r
  have hfib := Finset.sum_fiberwise_of_maps_to (s := suppOf lam) (t := selOf idx lam) (g := idx)
    (fun T hT => Finset.mem_image_of_mem idx hT) (fun T => lam T / β * (vec (idx T) r : ℝ))
  have h1 : ∑ a ∈ selOf idx lam, zetaOf idx lam β a * (vec a r : ℝ)
      = ∑ T ∈ suppOf lam, lam T / β * (vec (idx T) r : ℝ) := by
    rw [← hfib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [zetaOf, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [(Finset.mem_filter.mp hT).2]
  have h2 : ∑ T ∈ suppOf lam, lam T / β * (vec (idx T) r : ℝ)
      = ∑ T, lam T / β * ∑ j ∈ T, (coef r j : ℝ) := by
    unfold suppOf
    rw [Finset.sum_filter_of_ne]
    · exact Finset.sum_congr rfl fun T _ => by rw [hvec T r]
    · intro x _ hx h
      apply hx
      simp [h]
  have h3 : ∑ T, lam T / β * ∑ j ∈ T, (coef r j : ℝ)
      = (1 / β) * ∑ T, lam T * ∑ j ∈ T, (coef r j : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ => by ring
  rw [h1, h2, h3, hEq r]
  field_simp

end CarrierSkel
