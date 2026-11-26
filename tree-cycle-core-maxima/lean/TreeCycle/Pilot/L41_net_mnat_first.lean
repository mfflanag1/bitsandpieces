import TreeCycle.Pilot.DefsNetwork
import TreeCycle.Pilot.DefsCommon

/-!
# Pilot lemma L41: `net_mnat_first`

Group: network. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L41_net_mnat_first.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `lem:network`(a), sector 1: `g(Z) = -P max(|Y| - |Z| - 1, 0)` is a concave function of `|Z|`.

**Proof hint.** For `Z ⊆ Y`, `gOf ∅ Y _ Z = φ |Z|` with `φ m = -P * max ((|Y| : ℚ) - m - 1) 0` (`gOf, uFirst`,
`Finset.card_sdiff`). If `|Z₁| > |Z₂|`, take the first disjunct: sizes become `|Z₁|-1 ≥ |Z₂|` and
`|Z₂|+1`, and concavity of `φ` gives `φ a + φ b ≤ φ (a-1) + φ (b+1)` for `a > b` (check the cases of
the `max`, `P ≥ 0`). Otherwise `|Z₂| ≥ |Z₁|` and `i ∈ Z₁ \ Z₂`, so `Z₂ \ Z₁` is nonempty
(cardinality); take `j` there: the sizes of `Z₁-i+j` and `Z₂+i-j` are those of `Z₁` and `Z₂`
(`Finset.card_insert_of_not_mem`, `Finset.card_erase_of_mem`), equality. -/
theorem net_mnat_first {α : Type*} [DecidableEq α] (P : ℚ) (hP : 0 ≤ P) (Y : Finset α) :
    MNatConcave Y (gOf ∅ Y fun _ S => uFirst P S) := by
  have hg : ∀ Z ⊆ Y, gOf ∅ Y (fun _ S => uFirst P S) Z
      = -P * max ((Y.card : ℚ) - (Z.card : ℚ) - 1) 0 := by
    intro Z hZ
    have hc : ((Y \ Z).card : ℚ) + (Z.card : ℚ) = (Y.card : ℚ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hZ
    have e : (Y.card : ℚ) - (Z.card : ℚ) - 1 = ((Y \ Z).card : ℚ) - 1 := by linarith
    simp only [gOf, uFirst, Finset.inter_empty, e]
  have key : ∀ a b : ℚ, b + 1 ≤ a →
      max ((Y.card : ℚ) - (a - 1) - 1) 0 + max ((Y.card : ℚ) - (b + 1) - 1) 0
        ≤ max ((Y.card : ℚ) - a - 1) 0 + max ((Y.card : ℚ) - b - 1) 0 := by
    intro a b hab
    simp only [max_def]
    split_ifs <;> linarith
  have hcard1 : ∀ (s : Finset α) (a : α), a ∈ s → ((s.erase a).card : ℚ) + 1 = (s.card : ℚ) := by
    intro s a ha
    exact_mod_cast Finset.card_erase_add_one ha
  have hcard2 : ∀ (s : Finset α) (a : α), a ∉ s → ((insert a s).card : ℚ) = (s.card : ℚ) + 1 := by
    intro s a ha
    rw [Finset.card_insert_of_notMem ha]
    push_cast
    ring
  unfold MNatConcave
  intro Z₁ h1 Z₂ h2 i hi
  unfold ExchangeAt
  have hiZ1 : i ∈ Z₁ := (Finset.mem_sdiff.mp hi).1
  have hiZ2 : i ∉ Z₂ := (Finset.mem_sdiff.mp hi).2
  by_cases hj : ∃ j, j ∈ Z₂ ∧ j ∉ Z₁
  · obtain ⟨j, hjZ2, hjZ1⟩ := hj
    refine Or.inr ⟨j, Finset.mem_sdiff.mpr ⟨hjZ2, hjZ1⟩, ?_⟩
    have s1 : insert j (Z₁.erase i) ⊆ Y :=
      Finset.insert_subset_iff.mpr ⟨h2 hjZ2, (Finset.erase_subset _ _).trans h1⟩
    have s2 : insert i (Z₂.erase j) ⊆ Y :=
      Finset.insert_subset_iff.mpr ⟨h1 hiZ1, (Finset.erase_subset _ _).trans h2⟩
    have jn : j ∉ Z₁.erase i := fun h => hjZ1 (Finset.mem_of_mem_erase h)
    have in' : i ∉ Z₂.erase j := fun h => hiZ2 (Finset.mem_of_mem_erase h)
    have c1 : ((insert j (Z₁.erase i)).card : ℚ) = (Z₁.card : ℚ) := by
      rw [hcard2 _ _ jn]
      linarith [hcard1 Z₁ i hiZ1]
    have c2 : ((insert i (Z₂.erase j)).card : ℚ) = (Z₂.card : ℚ) := by
      rw [hcard2 _ _ in']
      linarith [hcard1 Z₂ j hjZ2]
    rw [hg Z₁ h1, hg Z₂ h2, hg _ s1, hg _ s2]
    simp only [c1, c2, le_refl]
  · push_neg at hj
    have hsub : Z₂ ⊆ Z₁ := fun x hx => hj x hx
    have hss : Z₂ ⊂ Z₁ := (Finset.ssubset_iff_of_subset hsub).mpr ⟨i, hiZ1, hiZ2⟩
    have hlt : Z₂.card + 1 ≤ Z₁.card := Finset.card_lt_card hss
    have hlt' : (Z₂.card : ℚ) + 1 ≤ (Z₁.card : ℚ) := by exact_mod_cast hlt
    refine Or.inl ?_
    have s1 : Z₁.erase i ⊆ Y := (Finset.erase_subset _ _).trans h1
    have s2 : insert i Z₂ ⊆ Y := Finset.insert_subset_iff.mpr ⟨h1 hiZ1, h2⟩
    have c1 : ((Z₁.erase i).card : ℚ) = (Z₁.card : ℚ) - 1 := by
      linarith [hcard1 Z₁ i hiZ1]
    have c2 : ((insert i Z₂).card : ℚ) = (Z₂.card : ℚ) + 1 := hcard2 Z₂ i hiZ2
    rw [hg Z₁ h1, hg Z₂ h2, hg _ s1, hg _ s2, c1, c2]
    have hk := key (Z₁.card : ℚ) (Z₂.card : ℚ) hlt'
    nlinarith [mul_le_mul_of_nonneg_left hk hP]

end TriMarket.Pilot
