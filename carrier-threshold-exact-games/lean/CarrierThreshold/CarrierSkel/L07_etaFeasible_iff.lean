import CarrierThreshold.CarrierSkel.DefsCommon

/-!
# Lemma L07: `etaFeasible_iff`

Group: farkas. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- The η-program with gain at least `γ` written as a row system (note.md l. 92–96).

**Proof hint.** `unfold EtaFeasible`; for the row form use `Sum.forall` twice and `Fin.forall_fin_succ` (or
`fin_cases`) on the last block. Rows `inl T`: `∑ i, ind T i * d i = ∑ i ∈ T, d i` (`ind`,
`ite_mul`, `one_mul`, `zero_mul`, `Finset.sum_ite_mem`, `Finset.univ_inter`). Rows `inr (inl
i)`: `∑ j, (if i ∈ S ∧ j = i then 1 else 0) * d j = if i ∈ S then d i else 0` (split on `i ∈ S`,
`Finset.sum_ite_eq'`). Rows `inr (inr 0/1/2)`: `γ ≤ ∑_S d`, `0 ≤ ∑ d`, `0 ≤ -∑ d`
(`Matrix.cons_val_zero`, `Matrix.cons_val_one`, `Finset.sum_neg_distrib`); the last two together
are `∑ d = 0` (`le_antisymm`). -/
theorem etaFeasible_iff {n : ℕ} (S : Finset (Fin n)) (s : Finset (Fin n) → ℝ) (γ : ℝ)
    (d : Fin n → ℝ) :
    EtaFeasible s S γ d ↔ ∀ k : EtaRow n, etaRhs s γ k ≤ ∑ i, etaRows S k i * d i := by
  have hind : ∀ T : Finset (Fin n), ∑ i, ind T i * d i = ∑ i ∈ T, d i := by
    intro T
    simp [ind, Finset.sum_ite_mem]
  constructor
  · rintro ⟨h0, hT, hS, hγ⟩ k
    rcases k with T | i | r
    · simp only [etaRhs, etaRows]
      rw [hind]
      exact hT T
    · simp only [etaRhs, etaRows]
      by_cases hi : i ∈ S
      · simp [hi, hS i hi]
      · simp [hi]
    · fin_cases r
      · simp only [etaRhs, etaRows]
        simpa [hind] using hγ
      · simp [etaRhs, etaRows, h0]
      · simp [etaRhs, etaRows, h0]
  · intro h
    have h1 := h (Sum.inr (Sum.inr 1))
    have h2 := h (Sum.inr (Sum.inr 2))
    simp [etaRhs, etaRows, Finset.sum_neg_distrib] at h1 h2
    have h0 : ∑ i, d i = 0 := le_antisymm (by linarith) h1
    refine ⟨h0, ?_, ?_, ?_⟩
    · intro T
      have := h (Sum.inl T)
      simp only [etaRhs, etaRows] at this
      rwa [hind] at this
    · intro i hi
      have := h (Sum.inr (Sum.inl i))
      simpa [etaRhs, etaRows, hi] using this
    · have := h (Sum.inr (Sum.inr 0))
      simpa [etaRhs, etaRows, hind] using this

end CarrierSkel
