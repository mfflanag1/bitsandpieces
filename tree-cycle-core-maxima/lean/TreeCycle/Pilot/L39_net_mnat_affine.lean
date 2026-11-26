import TreeCycle.Pilot.DefsNetwork
import TreeCycle.Pilot.DefsCommon

/-!
# Pilot lemma L39: `net_mnat_affine`

Group: network. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L39_net_mnat_affine.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `lem:network`(a): adding a function `Z ↦ Σ_(e∈Z) c_e` (and a constant) does not affect (`eq:exchange`).

**Proof hint.** All sets in (`eq:exchange`) are subsets of `E` (`Finset.erase_subset`, `Finset.insert_subset`).
For `i ∈ Z₁ \ Z₂` and `j ∈ Z₂ \ Z₁`: `c(Z₁-i) + c(Z₂+i) = c(Z₁) + c(Z₂)` and
`c(Z₁-i+j) + c(Z₂+i-j) = c(Z₁) + c(Z₂)` (`Finset.sum_erase_eq_sub`, `Finset.sum_insert`,
`Finset.mem_erase`). Rewrite every `g` by `hg`, take the disjunct from `hh`, `linarith`. -/
theorem net_mnat_affine {α : Type*} [DecidableEq α] {E : Finset α} {g h : Finset α → ℚ}
    (c : α → ℚ) (c₀ : ℚ) (hh : MNatConcave E h)
    (hg : ∀ Z ⊆ E, g Z = h Z + ∑ e ∈ Z, c e + c₀) : MNatConcave E g := by
  unfold MNatConcave at hh ⊢
  intro Z₁ h1 Z₂ h2 i hi
  have hiZ1 : i ∈ Z₁ := (Finset.mem_sdiff.mp hi).1
  have hiZ2 : i ∉ Z₂ := (Finset.mem_sdiff.mp hi).2
  have hex := hh Z₁ h1 Z₂ h2 i hi
  unfold ExchangeAt at hex ⊢
  rcases hex with hL | ⟨j, hj, hR⟩
  · have s1 : Z₁.erase i ⊆ E := (Finset.erase_subset _ _).trans h1
    have s2 : insert i Z₂ ⊆ E := Finset.insert_subset_iff.mpr ⟨h1 hiZ1, h2⟩
    have e1 : ∑ e ∈ Z₁.erase i, c e + c i = ∑ e ∈ Z₁, c e := Finset.sum_erase_add _ _ hiZ1
    have e2 : ∑ e ∈ insert i Z₂, c e = c i + ∑ e ∈ Z₂, c e := Finset.sum_insert hiZ2
    refine Or.inl ?_
    rw [hg Z₁ h1, hg Z₂ h2, hg _ s1, hg _ s2]
    linarith
  · have hjZ2 : j ∈ Z₂ := (Finset.mem_sdiff.mp hj).1
    have hjZ1 : j ∉ Z₁ := (Finset.mem_sdiff.mp hj).2
    have s1 : insert j (Z₁.erase i) ⊆ E :=
      Finset.insert_subset_iff.mpr ⟨h2 hjZ2, (Finset.erase_subset _ _).trans h1⟩
    have s2 : insert i (Z₂.erase j) ⊆ E :=
      Finset.insert_subset_iff.mpr ⟨h1 hiZ1, (Finset.erase_subset _ _).trans h2⟩
    have jnot : j ∉ Z₁.erase i := fun h => hjZ1 (Finset.mem_of_mem_erase h)
    have inot : i ∉ Z₂.erase j := fun h => hiZ2 (Finset.mem_of_mem_erase h)
    have sA : ∑ e ∈ insert j (Z₁.erase i), c e = c j + ∑ e ∈ Z₁.erase i, c e :=
      Finset.sum_insert jnot
    have sB : ∑ e ∈ insert i (Z₂.erase j), c e = c i + ∑ e ∈ Z₂.erase j, c e :=
      Finset.sum_insert inot
    have sC : ∑ e ∈ Z₁.erase i, c e + c i = ∑ e ∈ Z₁, c e := Finset.sum_erase_add _ _ hiZ1
    have sD : ∑ e ∈ Z₂.erase j, c e + c j = ∑ e ∈ Z₂, c e := Finset.sum_erase_add _ _ hjZ2
    refine Or.inr ⟨j, hj, ?_⟩
    rw [hg Z₁ h1, hg Z₂ h2, hg _ s1, hg _ s2]
    linarith

end TriMarket.Pilot
