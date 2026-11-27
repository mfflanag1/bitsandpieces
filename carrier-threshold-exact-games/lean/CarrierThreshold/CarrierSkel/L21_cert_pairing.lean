import CarrierThreshold.CarrierSkel.DefsCommon

/-!
# Lemma L21: `cert_pairing`

Group: game. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Pairing the dual identity with a core displacement (note.md Separation step, l. 96): `μ d(S) + ∑
wt_i d_i < γ μ` for `d = x - ψ`.

**Proof hint.** Let `d i = x i - ψ i`; `∑ d = 0` (`hx.1`, `hψ.1`). Multiply the identity at `j` by `d j` and sum
over `j`: `μ ∑_S d + ∑_T lam T ∑_{i∈T} d i + ∑ wt d = β ∑ d = 0` (`Finset.sum_mul`,
`Finset.sum_add_distrib`, `Finset.sum_comm`, `ind`, `Finset.sum_ite_mem`, `Finset.univ_inter`).
Since `∑_{i∈T} d i ≥ -slack w ψ T` (`hx.2 T`), `∑_T lam T ∑_T d ≥ -∑ lam slack > -γ μ`
(`Finset.sum_le_sum`, `mul_le_mul_of_nonneg_left`). Conclude with `linarith`. -/
theorem cert_pairing {n : ℕ} {w : Finset (Fin n) → ℝ} {ψ : Fin n → ℝ} (hψ : ψ ∈ Core w)
    {S : Finset (Fin n)} {γ μ : ℝ} {lam : Finset (Fin n) → ℝ} {wt : Fin n → ℝ}
    (hc : IsCert S (slack w ψ) γ μ lam wt) {x : Fin n → ℝ} (hx : x ∈ Core w) :
    μ * ∑ i ∈ S, (x i - ψ i) + ∑ i, wt i * (x i - ψ i) < γ * μ := by
  unfold IsCert at hc
  obtain ⟨hlam, -, -, ⟨β, hβ⟩, hcost⟩ := hc
  have hx' : ∑ i, x i = w univ ∧ ∀ T : Finset (Fin n), w T ≤ ∑ i ∈ T, x i := hx
  have hψ' : ∑ i, ψ i = w univ ∧ ∀ T : Finset (Fin n), w T ≤ ∑ i ∈ T, ψ i := hψ
  have hd0 : ∑ i, (x i - ψ i) = 0 := by
    rw [Finset.sum_sub_distrib, hx'.1, hψ'.1, sub_self]
  have key : ∀ T : Finset (Fin n), ∑ j, ind T j * (x j - ψ j) = ∑ i ∈ T, (x i - ψ i) := by
    intro T
    simp [ind, ite_mul, Finset.sum_ite_mem, Finset.univ_inter]
  have hsplit : ∑ j, (μ * ind S j + ∑ T, lam T * ind T j + wt j) * (x j - ψ j)
      = μ * ∑ i ∈ S, (x i - ψ i) + ∑ T, lam T * ∑ i ∈ T, (x i - ψ i) + ∑ i, wt i * (x i - ψ i) := by
    have e0 : ∑ j, (μ * ind S j + ∑ T, lam T * ind T j + wt j) * (x j - ψ j)
        = ∑ j, (μ * (ind S j * (x j - ψ j)) + ∑ T, lam T * (ind T j * (x j - ψ j))
            + wt j * (x j - ψ j)) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [add_mul, Finset.sum_mul, mul_assoc]
    rw [e0, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
    simp only [← Finset.mul_sum, key]
  have h2 : ∑ j, (μ * ind S j + ∑ T, lam T * ind T j + wt j) * (x j - ψ j) = 0 := by
    have h3 : ∑ j, (μ * ind S j + ∑ T, lam T * ind T j + wt j) * (x j - ψ j)
        = ∑ j, β * (x j - ψ j) := Finset.sum_congr rfl (fun j _ => by rw [hβ j])
    rw [h3, ← Finset.mul_sum, hd0, mul_zero]
  rw [hsplit] at h2
  have hT : ∀ T : Finset (Fin n), -slack w ψ T ≤ ∑ i ∈ T, (x i - ψ i) := by
    intro T
    unfold slack
    rw [Finset.sum_sub_distrib]
    linarith [hx'.2 T]
  have hlow : ∑ T, lam T * -slack w ψ T ≤ ∑ T, lam T * ∑ i ∈ T, (x i - ψ i) :=
    Finset.sum_le_sum (fun T _ => mul_le_mul_of_nonneg_left (hT T) (hlam T))
  have hneg : ∑ T, lam T * -slack w ψ T = -∑ T, lam T * slack w ψ T := by
    simp [mul_neg, Finset.sum_neg_distrib]
  linarith

end CarrierSkel
