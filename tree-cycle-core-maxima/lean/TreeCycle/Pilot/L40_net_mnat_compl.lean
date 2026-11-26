import TreeCycle.Pilot.DefsNetwork
import TreeCycle.Pilot.DefsCommon

/-!
# Pilot lemma L40: `net_mnat_compl`

Group: network. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L40_net_mnat_compl.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `lem:network`(a): reversing every trade replaces `g` by `Z ↦ g(E \ Z)`, which satisfies (`eq:exchange`) at `(Z₁,Z₂,i)` because `g` does at `(E\Z₂, E\Z₁, i)`, with the same `j`.

**Proof hint.** Apply `hg (E \ Z₂) (E \ Z₁) i` (`Finset.sdiff_subset`; `i ∈ (E\Z₂) \ (E\Z₁)` since `i ∈ Z₁ ⊆ E`,
`i ∉ Z₂`). Translate: `(E\Z₂).erase i = E \ insert i Z₂`, `insert i (E\Z₁) = E \ Z₁.erase i`,
and for `j ∈ (E\Z₁) \ (E\Z₂) = Z₂ \ Z₁`: `insert j ((E\Z₂).erase i) = E \ insert i (Z₂.erase j)`,
`insert i ((E\Z₁).erase j) = E \ insert j (Z₁.erase i)` (prove each by `ext x; simp; tauto` using
`Z₁, Z₂ ⊆ E`). Swap the two summands (`add_comm`). -/
theorem net_mnat_compl {α : Type*} [DecidableEq α] {E : Finset α} {g : Finset α → ℚ}
    (hg : MNatConcave E g) : MNatConcave E (fun Z => g (E \ Z)) := by
  unfold MNatConcave at hg ⊢
  intro Z₁ h1 Z₂ h2 i hi
  unfold ExchangeAt
  have hiZ1 : i ∈ Z₁ := (Finset.mem_sdiff.mp hi).1
  have hiZ2 : i ∉ Z₂ := (Finset.mem_sdiff.mp hi).2
  have hiE : i ∈ E := h1 hiZ1
  have eA : E \ Z₁.erase i = insert i (E \ Z₁) := by
    clear hg
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    by_cases hxE : x ∈ E <;> by_cases hx1 : x ∈ Z₁ <;> by_cases hxi : x = i <;> simp_all
  have eB : E \ insert i Z₂ = (E \ Z₂).erase i := by
    clear hg
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    by_cases hxE : x ∈ E <;> by_cases hx2 : x ∈ Z₂ <;> by_cases hxi : x = i <;> simp_all
  have eCD : ∀ j, j ∈ E → j ∈ Z₂ → j ∉ Z₁ →
      E \ insert j (Z₁.erase i) = insert i ((E \ Z₁).erase j) ∧
        E \ insert i (Z₂.erase j) = insert j ((E \ Z₂).erase i) := by
    intro j hjE hjZ2 hjZ1
    clear hg
    constructor
    · ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      by_cases hxE : x ∈ E <;> by_cases hx1 : x ∈ Z₁ <;> by_cases hxi : x = i <;>
        by_cases hxj : x = j <;> simp_all
    · ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      by_cases hxE : x ∈ E <;> by_cases hx2 : x ∈ Z₂ <;> by_cases hxi : x = i <;>
        by_cases hxj : x = j <;> simp_all
  have hi' : i ∈ (E \ Z₂) \ (E \ Z₁) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hiE, hiZ2⟩, fun h => (Finset.mem_sdiff.mp h).2 hiZ1⟩
  have H := hg (E \ Z₂) Finset.sdiff_subset (E \ Z₁) Finset.sdiff_subset i hi'
  unfold ExchangeAt at H
  show g (E \ Z₁) + g (E \ Z₂) ≤ g (E \ Z₁.erase i) + g (E \ insert i Z₂) ∨ _
  rw [eA, eB]
  rcases H with hL | ⟨j, hj, hR⟩
  · exact Or.inl (by linarith)
  · obtain ⟨hjA, hjB⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hjE, hjZ1⟩ := Finset.mem_sdiff.mp hjA
    have jZ2 : j ∈ Z₂ := by
      by_contra hc
      exact hjB (Finset.mem_sdiff.mpr ⟨hjE, hc⟩)
    obtain ⟨eC, eD⟩ := eCD j hjE jZ2 hjZ1
    refine Or.inr ⟨j, Finset.mem_sdiff.mpr ⟨jZ2, hjZ1⟩, ?_⟩
    beta_reduce
    rw [eC, eD]
    linarith

end TriMarket.Pilot
