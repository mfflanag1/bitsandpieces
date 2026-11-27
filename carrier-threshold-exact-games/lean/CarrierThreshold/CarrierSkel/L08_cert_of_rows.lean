import CarrierThreshold.CarrierSkel.DefsCommon

/-!
# Lemma L08: `cert_of_rows`

Group: farkas. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Decoding a Farkas certificate of the η-row system as an η-dual certificate: the dual identity `μ
1_S + ∑ λ_T 1_T + w = β 1_N` with cost below `γ μ` (note.md Lemma 5, l. 92–94).

**Proof hint.** Expand the sums over `EtaRow n` with `Fintype.sum_sum_type` and `Fin.sum_univ_three`, and the
`![…]` entries with `Matrix.cons_val_zero/one/two` (or `simp [etaRows, etaRhs]`). Nonnegativity
is `hc`; `wt i = 0` off `S` by `if_neg`. For the identity take `β = c (inr (inr 2)) - c (inr
(inr 1))`: `h0 j` reads `∑_T c_T ind T j + (if j ∈ S then c_j else 0) + c₀ ind S j + c₁ - c₂ =
0` (the middle block: `Finset.sum_ite_eq` after rewriting `i ∈ S ∧ j = i`); rearrange with
`linarith`. The cost: `hpos` is `∑_T c_T (-s T) + c₀ γ > 0`. -/
theorem cert_of_rows {n : ℕ} (S : Finset (Fin n)) (s : Finset (Fin n) → ℝ) (γ : ℝ)
    (c : EtaRow n → ℝ) (hc : ∀ k, 0 ≤ c k) (h0 : ∀ i, ∑ k, c k * etaRows S k i = 0)
    (hpos : 0 < ∑ k, c k * etaRhs s γ k) :
    IsCert S s γ (c (Sum.inr (Sum.inr 0))) (fun T => c (Sum.inl T))
      (fun i => if i ∈ S then c (Sum.inr (Sum.inl i)) else 0) := by
  have hmid : ∀ j, ∑ i : Fin n, c (Sum.inr (Sum.inl i)) * (if i ∈ S ∧ j = i then (1:ℝ) else 0)
      = if j ∈ S then c (Sum.inr (Sum.inl j)) else 0 := by
    intro j
    by_cases hj : j ∈ S
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro i _ hi; simp [Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ j) h
    · rw [if_neg hj]
      apply Finset.sum_eq_zero
      intro i _
      by_cases h : j = i
      · subst h; simp [hj]
      · simp [h]
  have hexp : ∀ j, ∑ k, c k * etaRows S k j
      = ∑ T, c (Sum.inl T) * ind T j + (if j ∈ S then c (Sum.inr (Sum.inl j)) else 0)
        + c (Sum.inr (Sum.inr 0)) * ind S j + c (Sum.inr (Sum.inr 1)) - c (Sum.inr (Sum.inr 2)) := by
    intro j
    rw [← hmid j]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_three, etaRows, ind, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one,
      mul_neg, add_assoc, sub_eq_add_neg]
  have hcost : ∑ T, c (Sum.inl T) * s T < γ * c (Sum.inr (Sum.inr 0)) := by
    have e := hpos
    simp only [Fintype.sum_sum_type, Fin.sum_univ_three, etaRhs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero,
      Finset.sum_const_zero, add_zero] at e
    have e2 : ∑ T, c (Sum.inl T) * (-s T) = -∑ T, c (Sum.inl T) * s T := by
      simp [mul_neg, Finset.sum_neg_distrib]
    linarith
  refine ⟨fun T => hc _, fun i => ?_, fun i hi => ?_, ⟨c (Sum.inr (Sum.inr 2)) - c (Sum.inr (Sum.inr 1)), fun j => ?_⟩, hcost⟩
  · by_cases h : i ∈ S <;> simp [h, hc]
  · simp [hi]
  · have h := hexp j
    dsimp only
    linarith [h0 j, h]

end CarrierSkel
