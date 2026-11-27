import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.L10_cert_pos
import CarrierThreshold.CarrierSkel.L15_slack_facts
import CarrierThreshold.CarrierSkel.L20_two_level_witness
import CarrierThreshold.CarrierSkel.L21_cert_pairing
import CarrierThreshold.CarrierSkel.L22_two_level_form

/-!
# Lemma L23: `three_levels`

Group: game. Difficulty guess: medium. Uses: `cert_pos` (L10_cert_pos), `slack_facts` (L15_slack_facts), `two_level_witness` (L20_two_level_witness), `cert_pairing` (L21_cert_pairing), `two_level_form` (L22_two_level_form).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Separation step (note.md l. 96): the floor multipliers of a certificate of value below `γ μ`
take at least three distinct values on `S`.

**Proof hint.** `by_contra h`; `two_level_form` gives `α, δ, A`. `two_level_witness` for `A` gives `x` with
`d(S) ≥ γ`, `d(A) ≥ γ` (`d = x - ψ`). Since `wt = 0` off `S`, `∑_i wt i d i = ∑_{i∈S} (α + δ ind
A i) d i = α d(S) + δ d(A) ≥ 0` (`Finset.sum_subset`, `Finset.sum_add_distrib`,
`Finset.mul_sum`, `Finset.sum_ite_mem`, `Finset.inter_eq_right.mpr hA`). `cert_pairing` gives `μ
d(S) + ∑ wt d < γ μ`, so `μ d(S) < γ μ`; with `μ > 0` (`cert_pos`, `slack_facts`) this
contradicts `d(S) ≥ γ` (`nlinarith`). -/
theorem three_levels {n : ℕ} {w : Finset (Fin n) → ℝ} (hw : Exact w) {ψ : Fin n → ℝ}
    (hψ : ψ ∈ Core w) {S : Finset (Fin n)} (hS2 : 2 ≤ S.card) {γ μ : ℝ} (hγ0 : 0 < γ)
    (hγ : ∀ C ⊆ S, C.Nonempty → C ≠ S → γ ≤ slack w ψ (Sᶜ ∪ C) - slack w ψ C)
    {lam : Finset (Fin n) → ℝ} {wt : Fin n → ℝ} (hc : IsCert S (slack w ψ) γ μ lam wt) :
    ThreeLevels S wt := by
  have hc' := hc
  unfold IsCert at hc'
  obtain ⟨-, hwt, hwtS, -, -⟩ := hc'
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hs : ∀ T, 0 ≤ slack w ψ T := (slack_facts hw hψ).2.1
  have hμ : 0 < μ := (cert_pos hc hs hγ0 hSne).1
  by_contra h
  obtain ⟨α, δ, hα, hδ, A, hA, hAne, hform⟩ := two_level_form hwt hSne h
  obtain ⟨x, hxC, hγS, hγA⟩ := two_level_witness hw hψ hS2 hγ hA hAne
  have hpair := cert_pairing hψ hc hxC
  have hsplit : ∑ i, wt i * (x i - ψ i) = ∑ i ∈ S, wt i * (x i - ψ i) :=
    (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by rw [hwtS i hi, zero_mul])).symm
  have hkey : ∑ i ∈ S, wt i * (x i - ψ i) = α * ∑ i ∈ S, (x i - ψ i) + δ * ∑ i ∈ A, (x i - ψ i) := by
    have e1 : ∑ i ∈ S, wt i * (x i - ψ i)
        = ∑ i ∈ S, (α * (x i - ψ i) + δ * (if i ∈ A then (x i - ψ i) else 0)) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [hform i hi, ind]
      split_ifs <;> ring
    rw [e1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hA]
  have hpos1 : 0 ≤ α * ∑ i ∈ S, (x i - ψ i) := mul_nonneg hα (by linarith)
  have hpos2 : 0 ≤ δ * ∑ i ∈ A, (x i - ψ i) := mul_nonneg hδ (by linarith)
  have hwd : 0 ≤ ∑ i, wt i * (x i - ψ i) := by
    rw [hsplit, hkey]
    linarith
  have hmul : μ * γ ≤ μ * ∑ i ∈ S, (x i - ψ i) := mul_le_mul_of_nonneg_left hγS hμ.le
  nlinarith

end CarrierSkel
