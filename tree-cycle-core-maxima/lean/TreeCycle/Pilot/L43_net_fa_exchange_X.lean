import TreeCycle.Pilot.DefsNetwork
import TreeCycle.Pilot.DefsCommon

/-!
# Pilot lemma L43: `net_fa_exchange_X`

Group: network. Difficulty guess: hard. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L43_net_fa_exchange_X.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `lem:network`(a), interior sectors, the case `i ∈ X`, for `h = f·a`.

**Proof hint.** Paper: let `f_k = f(Z_k)` (`f = 1` iff `Y ⊄ Z`), `a_k = a(Z_k)`, `x_k` maximisers. Moving `i ∈ X`
does not change `f`. If `i ≠ x₁` (or `Z₁ ∩ X = ∅`): first disjunct, `a(Z₁-i) = a₁`,
`a(Z₂+i) ≥ a₂`. Let `i = x₁` (`a₁ = c_i`). If `f₁ = 0`: first disjunct, `h(Z₂+i) ≥ a₂f₂`. If
`f₁ = 1, f₂ = 0`: some `y ∈ Y \ Z₁` lies in `Z₂` (as `Y ⊆ Z₂`); `j = y` gives
`h(Z₂+i-y) ≥ c_i = a₁` (now `Y ⊄`). If `f₁ = f₂ = 1` and `x₂ ∈ Z₂ \ Z₁`: `j = x₂`. Otherwise
first disjunct with `a(Z₁-i) ≥ a₂`, `a(Z₂+i) ≥ a₁`. Use `hc` for `a ≥ 0`. -/
theorem net_fa_exchange_X {α : Type*} [DecidableEq α] {X Y : Finset α} (hXY : Disjoint X Y)
    (c : α → ℚ) (hc : ∀ x, 0 ≤ c x) {Z₁ Z₂ : Finset α} (h₁ : Z₁ ⊆ X ∪ Y)
    (h₂ : Z₂ ⊆ X ∪ Y) {i : α} (hi : i ∈ Z₁ \ Z₂) (hiX : i ∈ X) :
    ExchangeAt (fa X Y c) Z₁ Z₂ i := by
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
  have hiY : i ∉ Y := fun h => Finset.disjoint_left.mp hXY hiX h
  obtain ⟨hiZ₁, hiZ₂⟩ := Finset.mem_sdiff.mp hi
  have hfa_eq : ∀ S : Finset α, fa X Y c S = (if Y ⊆ S then 0 else 1) * maxOr0 (S ∩ X) c :=
    fun S => rfl
  have hfnn : ∀ S : Finset α, 0 ≤ fa X Y c S := by
    intro S
    rw [hfa_eq]
    apply mul_nonneg
    · split_ifs <;> norm_num
    · exact hnonneg _
  have hval1 : ∀ (S : Finset α) (y : α), y ∈ Y → y ∉ S → fa X Y c S = maxOr0 (S ∩ X) c := by
    intro S y hy hyS
    rw [hfa_eq, if_neg (fun h => hyS (h hy)), one_mul]
  have hval0 : ∀ S : Finset α, Y ⊆ S → fa X Y c S = 0 := by
    intro S h
    rw [hfa_eq, if_pos h, zero_mul]
  have hD2 : ∀ S : Finset α, fa X Y c S ≤ fa X Y c (insert i S) := by
    intro S
    by_cases hYS : Y ⊆ S
    · rw [hval0 S hYS]
      exact hfnn _
    · have hYi : ¬ Y ⊆ insert i S := fun h =>
        hYS (fun y hy => (Finset.mem_insert.mp (h hy)).resolve_left (fun e => hiY (e ▸ hy)))
      rw [hfa_eq, hfa_eq, if_neg hYS, if_neg hYi, one_mul, one_mul]
      exact hmono _ _ (fun y hy => Finset.mem_inter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp hy).2⟩)
  have hci : c i ≤ maxOr0 (insert i Z₂ ∩ X) c :=
    hle _ i (Finset.mem_inter.mpr ⟨Finset.mem_insert_self i Z₂, hiX⟩)
  dsimp only [ExchangeAt]
  obtain ⟨x₁, hx₁, hx₁max⟩ :=
    Finset.exists_max_image (Z₁ ∩ X) c ⟨i, Finset.mem_inter.mpr ⟨hiZ₁, hiX⟩⟩
  have ha₁ : maxOr0 (Z₁ ∩ X) c = c x₁ := hmaxeq _ x₁ hx₁ hx₁max
  have hx₁Z : x₁ ∈ Z₁ := (Finset.mem_inter.mp hx₁).1
  have hx₁X : x₁ ∈ X := (Finset.mem_inter.mp hx₁).2
  by_cases hY1 : Y ⊆ Z₁
  · -- f₁ = 0: first disjunct
    left
    have hY1e : Y ⊆ Z₁.erase i := fun y hy =>
      Finset.mem_erase.mpr ⟨fun e => hiY (e ▸ hy), hY1 hy⟩
    rw [hval0 Z₁ hY1, hval0 _ hY1e]
    linarith [hD2 Z₂]
  · obtain ⟨y₁, hy₁Y, hy₁Z⟩ := Finset.not_subset.mp hY1
    have hvalZ1 : fa X Y c Z₁ = maxOr0 (Z₁ ∩ X) c := hval1 Z₁ y₁ hy₁Y hy₁Z
    have hZ1e : fa X Y c (Z₁.erase i) = maxOr0 (Z₁.erase i ∩ X) c :=
      hval1 _ y₁ hy₁Y (fun h => hy₁Z (Finset.mem_of_mem_erase h))
    by_cases hx1 : x₁ = i
    · rw [hx1] at ha₁
      by_cases hY2 : Y ⊆ Z₂
      · -- f₁ = 1, f₂ = 0: second disjunct with j = y₁
        right
        refine ⟨y₁, Finset.mem_sdiff.mpr ⟨hY2 hy₁Y, hy₁Z⟩, ?_⟩
        have hnot : y₁ ∉ insert i (Z₂.erase y₁) := by
          intro h
          rcases Finset.mem_insert.mp h with e | h'
          · exact hiY (e ▸ hy₁Y)
          · exact (Finset.mem_erase.mp h').1 rfl
        have hvalB : fa X Y c (insert i (Z₂.erase y₁)) = maxOr0 (insert i (Z₂.erase y₁) ∩ X) c :=
          hval1 _ y₁ hy₁Y hnot
        have hB : c i ≤ maxOr0 (insert i (Z₂.erase y₁) ∩ X) c :=
          hle _ i (Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hiX⟩)
        rw [hvalZ1, hval0 Z₂ hY2, hvalB, ha₁]
        linarith [hnonneg (insert y₁ (Z₁.erase i) ∩ X), hfnn (insert y₁ (Z₁.erase i))]
      · by_cases hS2 : (Z₂ ∩ X).Nonempty
        · obtain ⟨x₂, hx₂, hx₂max⟩ := Finset.exists_max_image (Z₂ ∩ X) c hS2
          have ha₂ : maxOr0 (Z₂ ∩ X) c = c x₂ := hmaxeq _ x₂ hx₂ hx₂max
          have hx₂Z : x₂ ∈ Z₂ := (Finset.mem_inter.mp hx₂).1
          have hx₂X : x₂ ∈ X := (Finset.mem_inter.mp hx₂).2
          have hx₂ne : x₂ ≠ i := fun h => hiZ₂ (h ▸ hx₂Z)
          obtain ⟨y₂, hy₂Y, hy₂Z⟩ := Finset.not_subset.mp hY2
          have hvalZ2 : fa X Y c Z₂ = maxOr0 (Z₂ ∩ X) c := hval1 Z₂ y₂ hy₂Y hy₂Z
          have hZ2i : fa X Y c (insert i Z₂) = maxOr0 (insert i Z₂ ∩ X) c := by
            refine hval1 _ y₂ hy₂Y ?_
            intro h
            rcases Finset.mem_insert.mp h with e | h'
            · exact hiY (e ▸ hy₂Y)
            · exact hy₂Z h'
          by_cases hx2 : x₂ ∈ Z₁
          · left
            have h1 : c x₂ ≤ maxOr0 (Z₁.erase i ∩ X) c :=
              hle _ x₂ (Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hx₂ne, hx2⟩, hx₂X⟩)
            rw [hvalZ1, hvalZ2, hZ1e, hZ2i, ha₁, ha₂]
            linarith [hci]
          · right
            refine ⟨x₂, Finset.mem_sdiff.mpr ⟨hx₂Z, hx2⟩, ?_⟩
            have hnotA : y₁ ∉ insert x₂ (Z₁.erase i) := by
              intro h
              rcases Finset.mem_insert.mp h with e | h'
              · exact (Finset.disjoint_left.mp hXY hx₂X) (e ▸ hy₁Y)
              · exact hy₁Z (Finset.mem_of_mem_erase h')
            have hnotB : y₂ ∉ insert i (Z₂.erase x₂) := by
              intro h
              rcases Finset.mem_insert.mp h with e | h'
              · exact hiY (e ▸ hy₂Y)
              · exact hy₂Z (Finset.mem_of_mem_erase h')
            have hvalA : fa X Y c (insert x₂ (Z₁.erase i)) =
                maxOr0 (insert x₂ (Z₁.erase i) ∩ X) c := hval1 _ y₁ hy₁Y hnotA
            have hvalB : fa X Y c (insert i (Z₂.erase x₂)) =
                maxOr0 (insert i (Z₂.erase x₂) ∩ X) c := hval1 _ y₂ hy₂Y hnotB
            have h1 : c x₂ ≤ maxOr0 (insert x₂ (Z₁.erase i) ∩ X) c :=
              hle _ x₂ (Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hx₂X⟩)
            have h2 : c i ≤ maxOr0 (insert i (Z₂.erase x₂) ∩ X) c :=
              hle _ i (Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hiX⟩)
            rw [hvalZ1, hvalZ2, hvalA, hvalB, ha₁, ha₂]
            linarith
        · -- Z₂ ∩ X empty
          left
          obtain ⟨y₂, hy₂Y, hy₂Z⟩ := Finset.not_subset.mp hY2
          have hvalZ2 : fa X Y c Z₂ = maxOr0 (Z₂ ∩ X) c := hval1 Z₂ y₂ hy₂Y hy₂Z
          have hZ2i : fa X Y c (insert i Z₂) = maxOr0 (insert i Z₂ ∩ X) c := by
            refine hval1 _ y₂ hy₂Y ?_
            intro h
            rcases Finset.mem_insert.mp h with e | h'
            · exact hiY (e ▸ hy₂Y)
            · exact hy₂Z h'
          have ha₂ : maxOr0 (Z₂ ∩ X) c = 0 := by
            unfold maxOr0
            rw [dif_neg hS2]
          rw [hvalZ1, hvalZ2, hZ1e, hZ2i, ha₁, ha₂]
          linarith [hci, hnonneg (Z₁.erase i ∩ X)]
    · -- x₁ ≠ i: first disjunct
      left
      have h1 : c x₁ ≤ maxOr0 (Z₁.erase i ∩ X) c :=
        hle _ x₁ (Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hx1, hx₁Z⟩, hx₁X⟩)
      have h2 := hD2 Z₂
      rw [hvalZ1, hZ1e]
      linarith

end TriMarket.Pilot
