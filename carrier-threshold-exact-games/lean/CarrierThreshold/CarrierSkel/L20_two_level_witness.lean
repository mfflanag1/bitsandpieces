import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.L15_slack_facts
import CarrierThreshold.CarrierSkel.L19_tight_point_bounds

/-!
# Lemma L20: `two_level_witness`

Group: game. Difficulty guess: medium. Uses: `slack_facts` (L15_slack_facts), `tight_point_bounds` (L19_tight_point_bounds).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- No two-level separator (note.md Lemma 3, l. 82–84): for every nonempty `A ⊆ S` some core point
raises both `S` and `A` by at least `γ`.

**Proof hint.** Case `A = S`: pick `i ∈ S`; `C = {i}` is nonempty and `≠ S` (card `1 < 2`); the second part of
`tight_point_bounds` with `hγ` bounds `∑_S`, and `∑_A = ∑_S`. Case `A ≠ S`: `C = S \ A` is
nonempty (`A ⊂ S`, `Finset.sdiff_nonempty`) and `≠ S` (it misses an element of `A`), and `S \ C
= A` (`Finset.sdiff_sdiff_eq_self hA`). Then `∑_A (x-ψ) = slack(Sᶜ∪C) ≥ γ + slack C ≥ γ`
(`slack_facts` for `slack C ≥ 0`) and `∑_S (x-ψ) ≥ γ` by the second part. -/
theorem two_level_witness {n : ℕ} {w : Finset (Fin n) → ℝ} (hw : Exact w) {ψ : Fin n → ℝ}
    (hψ : ψ ∈ Core w) {S : Finset (Fin n)} (hS2 : 2 ≤ S.card) {γ : ℝ}
    (hγ : ∀ C ⊆ S, C.Nonempty → C ≠ S → γ ≤ slack w ψ (Sᶜ ∪ C) - slack w ψ C)
    {A : Finset (Fin n)} (hA : A ⊆ S) (hAne : A.Nonempty) :
    ∃ x ∈ Core w, γ ≤ ∑ i ∈ S, (x i - ψ i) ∧ γ ≤ ∑ i ∈ A, (x i - ψ i) := by
  by_cases hAS : A = S
  · obtain ⟨i, hi⟩ := hAne
    have hCS : ({i} : Finset (Fin n)) ⊆ S := Finset.singleton_subset_iff.mpr (hA hi)
    have hne : ({i} : Finset (Fin n)) ≠ S := by
      intro h
      rw [← h, Finset.card_singleton] at hS2
      omega
    obtain ⟨x, hxC, _, hB⟩ := tight_point_bounds hw hψ hCS
    have hg := hγ {i} hCS (Finset.singleton_nonempty i) hne
    exact ⟨x, hxC, le_trans hg hB, by rw [hAS]; exact le_trans hg hB⟩
  · have hCne : (S \ A).Nonempty := by
      obtain ⟨j, hjS, hjA⟩ : ∃ j ∈ S, j ∉ A := by
        by_contra hcon
        push_neg at hcon
        exact hAS (Finset.Subset.antisymm hA (fun j hj => hcon j hj))
      exact ⟨j, Finset.mem_sdiff.mpr ⟨hjS, hjA⟩⟩
    have hCS : S \ A ⊆ S := Finset.sdiff_subset
    have hCne2 : S \ A ≠ S := by
      intro h
      obtain ⟨a, ha⟩ := hAne
      have haS : a ∈ S \ A := by
        rw [h]
        exact hA ha
      exact (Finset.mem_sdiff.mp haS).2 ha
    obtain ⟨x, hxC, hA', hB⟩ := tight_point_bounds hw hψ hCS
    have hsd : S \ (S \ A) = A := Finset.sdiff_sdiff_eq_self hA
    rw [hsd] at hA'
    have hg := hγ (S \ A) hCS hCne hCne2
    have hpos := (slack_facts hw hψ).2.1 (S \ A)
    refine ⟨x, hxC, le_trans hg hB, ?_⟩
    rw [hA']
    linarith

end CarrierSkel
