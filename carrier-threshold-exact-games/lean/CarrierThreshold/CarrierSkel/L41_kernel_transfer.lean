import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsCases

/-!
# Lemma L41: `kernel_transfer`

Group: quotient. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Independence passes to the quotient (note.md l. 104–106: "modulo `1_S, e_1, e_2` the residual
columns … remain independent").

**Proof hint.** Let `x j = ∑ T, y T * ind T j`. Then `∑ j, coef r j * x j = ∑ T, y T * ∑ j ∈ T, coef r j = 0`
(`Finset.mul_sum`, `Finset.sum_comm`, `Finset.sum_ite_mem`), so `hker x` gives `a`. Apply `hind`
with `a' = -a`, `y' j = if j ∈ S ∧ wt j ≠ 0 then a - x j else 0`, `z = y`: `y'` vanishes where
`wt = 0`; the identity `-a ind S j + x j + y' j = 0` holds in the three cases `j ∉ S` (`x j =
0`), `j ∈ S, wt j = 0` (`x j = a`), `j ∈ S, wt j ≠ 0`. Its last component is the claim. -/
theorem kernel_transfer {n : ℕ} {S : Finset (Fin n)} {lam : Finset (Fin n) → ℝ} {wt : Fin n → ℝ}
    (hind : IndepCols S lam wt) (coef : Fin 3 → Fin n → ℤ) (hker : KerProp S wt coef)
    (y : Finset (Fin n) → ℝ) (hy : ∀ T, lam T = 0 → y T = 0)
    (h0 : ∀ r, ∑ T, y T * ∑ j ∈ T, (coef r j : ℝ) = 0) : ∀ T, y T = 0 := by
  have hsub : ∀ (r : Fin 3) (T : Finset (Fin n)),
      ∑ j ∈ T, (coef r j : ℝ) = ∑ j, (coef r j : ℝ) * ind T j := by
    intro r T
    simp only [ind, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hx : ∀ r, ∑ j, (coef r j : ℝ) * (∑ T, y T * ind T j) = 0 := by
    intro r
    have e1 : ∑ j, (coef r j : ℝ) * (∑ T, y T * ind T j)
        = ∑ T, y T * ∑ j ∈ T, (coef r j : ℝ) := by
      calc ∑ j, (coef r j : ℝ) * (∑ T, y T * ind T j)
          = ∑ j, ∑ T, (coef r j : ℝ) * (y T * ind T j) :=
            Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
        _ = ∑ T, ∑ j, (coef r j : ℝ) * (y T * ind T j) := Finset.sum_comm
        _ = ∑ T, y T * ∑ j ∈ T, (coef r j : ℝ) :=
            Finset.sum_congr rfl fun T _ => by
              rw [hsub r T, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    exact h0 r
  obtain ⟨a, ha⟩ := hker (fun j => ∑ T, y T * ind T j) hx
  have hA : ∀ j, (j ∉ S → ∑ T, y T * ind T j = 0) ∧
      (j ∈ S → wt j = 0 → ∑ T, y T * ind T j = a) := ha
  refine (hind (-a) (fun j => if j ∈ S ∧ wt j ≠ 0 then a - ∑ T, y T * ind T j else 0) y
    (fun i hi => by simp [hi]) hy ?_).2.2
  intro j
  by_cases hS : j ∈ S
  · have h1 : ind S j = 1 := by simp [ind, hS]
    by_cases hw : wt j = 0
    · have h2 : (if j ∈ S ∧ wt j ≠ 0 then a - ∑ T, y T * ind T j else 0) = 0 := by
        simp [hS, hw]
      rw [h1, h2]
      have := (hA j).2 hS hw
      linarith
    · have h2 : (if j ∈ S ∧ wt j ≠ 0 then a - ∑ T, y T * ind T j else 0)
          = a - ∑ T, y T * ind T j := if_pos ⟨hS, hw⟩
      rw [h1, h2]
      ring
  · have h1 : ind S j = 0 := by simp [ind, hS]
    have h2 : (if j ∈ S ∧ wt j ≠ 0 then a - ∑ T, y T * ind T j else 0) = 0 :=
      if_neg fun h => hS h.1
    rw [h1, h2]
    have := (hA j).1 hS
    linarith

end CarrierSkel
