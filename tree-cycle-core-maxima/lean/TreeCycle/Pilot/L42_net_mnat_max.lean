import TreeCycle.Pilot.DefsNetwork
import TreeCycle.Pilot.DefsCommon

/-!
# Pilot lemma L42: `net_mnat_max`

Group: network. Difficulty guess: hard. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L42_net_mnat_max.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `lem:network`(a), sector `K` (`f ≡ 1`): `a(Z) = max_(x ∈ Z∩X) c_x` (0 on the empty set) satisfies (`eq:exchange`).

**Proof hint.** Paper case analysis with `a_k = a(Z_k)`, `x_k` a maximiser (`Finset.exists_max_image`). If
`Z₁ ∩ X = ∅` or `i ≠ x₁`: first disjunct, `a(Z₁-i) = a₁` and `a(Z₂+i) ≥ a₂`. If `i = x₁`: if some
maximiser `x₂ ∈ Z₂ \ Z₁`, take `j = x₂`: `a(Z₁-i+j) ≥ a₂`, `a(Z₂+i-j) ≥ c_i = a₁`. Otherwise
`x₂ ∈ Z₁ - i` (or `Z₂ ∩ X = ∅`, `a₂ = 0`): first disjunct, `a(Z₁-i) ≥ a₂`, `a(Z₂+i) ≥ a₁`.
Useful facts: `maxOr0` is monotone in the set and `≥ c x` for `x` in the set, `≥ 0`
(`Finset.le_sup'`, `Finset.sup'_le`, `Finset.sup'_mono`); prove these as local `have`s. -/
theorem net_mnat_max {α : Type*} [DecidableEq α] (X : Finset α) (c : α → ℚ) (hc : ∀ x, 0 ≤ c x) :
    MNatConcave X (fun Z => maxOr0 (Z ∩ X) c) := by
  have hnonneg : ∀ B : Finset α, 0 ≤ maxOr0 B c := by
    intro B
    unfold maxOr0
    split_ifs with hne
    · obtain ⟨x, hx⟩ := hne
      exact le_trans (hc x) (Finset.le_sup' c hx)
    · exact le_rfl
  have hle : ∀ (B : Finset α) (x : α), x ∈ B → c x ≤ maxOr0 B c := by
    intro B x hx
    have hne : B.Nonempty := ⟨x, hx⟩
    unfold maxOr0
    rw [dif_pos hne]
    exact Finset.le_sup' c hx
  have hup : ∀ (B : Finset α) (h : ℚ), 0 ≤ h → (∀ x ∈ B, c x ≤ h) → maxOr0 B c ≤ h := by
    intro B h h0 hB
    unfold maxOr0
    split_ifs with hne
    · exact Finset.sup'_le _ _ (fun x hx => hB x hx)
    · exact h0
  have hmono : ∀ (B B' : Finset α), B ⊆ B' → maxOr0 B c ≤ maxOr0 B' c := by
    intro B B' hBB'
    exact hup B _ (hnonneg B') (fun x hx => hle B' x (hBB' hx))
  have hmaxeq : ∀ (B : Finset α) (x : α), x ∈ B → (∀ y ∈ B, c y ≤ c x) →
      maxOr0 B c = c x := by
    intro B x hx hB
    exact le_antisymm (hup B _ (hc x) hB) (hle B x hx)
  unfold MNatConcave
  intro Z₁ hZ₁ Z₂ hZ₂ i hi
  obtain ⟨hiZ₁, hiZ₂⟩ := Finset.mem_sdiff.mp hi
  have hiX : i ∈ X := hZ₁ hiZ₁
  dsimp only [ExchangeAt]
  obtain ⟨x₁, hx₁, hx₁max⟩ :=
    Finset.exists_max_image (Z₁ ∩ X) c ⟨i, Finset.mem_inter.mpr ⟨hiZ₁, hiX⟩⟩
  have ha₁ : maxOr0 (Z₁ ∩ X) c = c x₁ := hmaxeq _ x₁ hx₁ hx₁max
  have hx₁Z : x₁ ∈ Z₁ := (Finset.mem_inter.mp hx₁).1
  have hx₁X : x₁ ∈ X := (Finset.mem_inter.mp hx₁).2
  have hci : c i ≤ maxOr0 (insert i Z₂ ∩ X) c :=
    hle _ i (Finset.mem_inter.mpr ⟨Finset.mem_insert_self i Z₂, hiX⟩)
  by_cases hx1 : x₁ = i
  · rw [hx1] at ha₁
    by_cases hS2 : (Z₂ ∩ X).Nonempty
    · obtain ⟨x₂, hx₂, hx₂max⟩ := Finset.exists_max_image (Z₂ ∩ X) c hS2
      have ha₂ : maxOr0 (Z₂ ∩ X) c = c x₂ := hmaxeq _ x₂ hx₂ hx₂max
      have hx₂Z : x₂ ∈ Z₂ := (Finset.mem_inter.mp hx₂).1
      have hx₂X : x₂ ∈ X := (Finset.mem_inter.mp hx₂).2
      have hx₂ne : x₂ ≠ i := fun h => hiZ₂ (h ▸ hx₂Z)
      by_cases hx2 : x₂ ∈ Z₁
      · left
        have h1 : c x₂ ≤ maxOr0 (Z₁.erase i ∩ X) c :=
          hle _ x₂ (Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hx₂ne, hx2⟩, hx₂X⟩)
        linarith
      · right
        refine ⟨x₂, Finset.mem_sdiff.mpr ⟨hx₂Z, hx2⟩, ?_⟩
        have h1 : c x₂ ≤ maxOr0 (insert x₂ (Z₁.erase i) ∩ X) c :=
          hle _ x₂ (Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hx₂X⟩)
        have h2 : c i ≤ maxOr0 (insert i (Z₂.erase x₂) ∩ X) c :=
          hle _ i (Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hiX⟩)
        linarith
    · left
      have ha₂ : maxOr0 (Z₂ ∩ X) c = 0 := by
        unfold maxOr0
        rw [dif_neg hS2]
      have h3 := hnonneg (Z₁.erase i ∩ X)
      linarith
  · left
    have h1 : c x₁ ≤ maxOr0 (Z₁.erase i ∩ X) c :=
      hle _ x₁ (Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hx1, hx₁Z⟩, hx₁X⟩)
    have h2 : maxOr0 (Z₂ ∩ X) c ≤ maxOr0 (insert i Z₂ ∩ X) c :=
      hmono _ _ (fun y hy => Finset.mem_inter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp hy).2⟩)
    linarith

end TriMarket.Pilot
