import CarrierThreshold.CarrierSkel.DefsCommon

/-!
# Lemma L19: `tight_point_bounds`

Group: game. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Carrier lift (note.md Lemma 2, l. 79–80, and the first case of Lemma 3, l. 83): a core point `x`
tight at `Sᶜ ∪ C` has `(x - ψ)(S \ C) = slack(Sᶜ ∪ C)` and `(x - ψ)(S) ≥ slack(Sᶜ ∪ C) -
slack(C)`.

**Proof hint.** Take `x` from `hw (Sᶜ ∪ C)`. `S \ C = (Sᶜ ∪ C)ᶜ` (`ext`; `Finset.mem_sdiff`, `Finset.mem_compl`,
`Finset.mem_union`, using `hC`). By `Finset.sum_compl_add_sum`, `∑_{S\C} x = w univ - w(Sᶜ ∪ C)`
and `∑_{S\C} ψ = w univ - ∑_{Sᶜ∪C} ψ` (`hx.1`, `hψ.1`); this gives the first claim
(`Finset.sum_sub_distrib`, `slack`). For the second, `∑_S (x-ψ) = ∑_{S\C}(x-ψ) + ∑_C (x-ψ)`
(`Finset.sum_sdiff hC`) and `∑_C x ≥ w C` (`hx.2 C`). -/
theorem tight_point_bounds {n : ℕ} {w : Finset (Fin n) → ℝ} (hw : Exact w) {ψ : Fin n → ℝ}
    (hψ : ψ ∈ Core w) {S C : Finset (Fin n)} (hC : C ⊆ S) :
    ∃ x ∈ Core w, ∑ i ∈ S \ C, (x i - ψ i) = slack w ψ (Sᶜ ∪ C) ∧
      slack w ψ (Sᶜ ∪ C) - slack w ψ C ≤ ∑ i ∈ S, (x i - ψ i) := by
  obtain ⟨x, hxC, hxeq⟩ := hw (Sᶜ ∪ C)
  have hxc : ∑ i, x i = w univ ∧ ∀ T : Finset (Fin n), w T ≤ ∑ i ∈ T, x i := hxC
  have hψ' : ∑ i, ψ i = w univ ∧ ∀ T : Finset (Fin n), w T ≤ ∑ i ∈ T, ψ i := hψ
  have hcompl : S \ C = (Sᶜ ∪ C)ᶜ := by
    ext i
    simp [Finset.mem_sdiff]
  have hx1 : ∑ i ∈ S \ C, x i = w univ - w (Sᶜ ∪ C) := by
    have h := Finset.sum_compl_add_sum (Sᶜ ∪ C) x
    rw [hxeq, hxc.1] at h
    rw [hcompl]
    linarith
  have hψ1 : ∑ i ∈ S \ C, ψ i = w univ - ∑ i ∈ Sᶜ ∪ C, ψ i := by
    have h := Finset.sum_compl_add_sum (Sᶜ ∪ C) ψ
    rw [hcompl]
    linarith [hψ'.1]
  have hA : ∑ i ∈ S \ C, (x i - ψ i) = slack w ψ (Sᶜ ∪ C) := by
    rw [Finset.sum_sub_distrib, hx1, hψ1]
    unfold slack
    ring
  have hB : slack w ψ (Sᶜ ∪ C) - slack w ψ C ≤ ∑ i ∈ S, (x i - ψ i) := by
    have hsd : ∑ i ∈ S \ C, (x i - ψ i) + ∑ i ∈ C, (x i - ψ i) = ∑ i ∈ S, (x i - ψ i) :=
      Finset.sum_sdiff hC
    rw [← hsd, hA, Finset.sum_sub_distrib]
    have h2 := hxc.2 C
    unfold slack
    linarith
  exact ⟨x, hxC, hA, hB⟩

end CarrierSkel
