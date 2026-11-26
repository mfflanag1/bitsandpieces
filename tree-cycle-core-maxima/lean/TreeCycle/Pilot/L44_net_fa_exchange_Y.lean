import TreeCycle.Pilot.DefsNetwork
import TreeCycle.Pilot.DefsCommon

/-!
# Pilot lemma L44: `net_fa_exchange_Y`

Group: network. Difficulty guess: hard. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L44_net_fa_exchange_Y.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `lem:network`(a), interior sectors, the case `i ∈ Y`, for `h = f·a`.

**Proof hint.** Paper: `f(Z₁-i) = 1` and `a(Z₁-i) = a₁` (`i ∉ X` by disjointness), so the first disjunct gives
`a₁ + a₂·f(Z₂+i)`, which suffices unless `f₂ = 1` and `Y \ Z₂ = {i}` (then `f(Z₂+i) = 0`). In that
case: if `f₁ = 0`, either a maximiser `x₂ ∈ Z₂ \ Z₁` and `j = x₂` gives `h(Z₁-i+j) ≥ a₂`, or
`x₂ ∈ Z₁` and `a₁ ≥ a₂` (first disjunct), or `a₂ = 0`. If `f₁ = 1`, some `y ∈ Y \ Z₁` differs from
`i`, lies in `Z₂`, and `j = y` gives `h(Z₁-i+y) + h(Z₂+i-y) = a₁ + a₂` (`y ∉ X`, so `a`
unchanged; neither set contains all of `Y`). -/
theorem net_fa_exchange_Y {α : Type*} [DecidableEq α] {X Y : Finset α} (hXY : Disjoint X Y)
    (c : α → ℚ) (hc : ∀ x, 0 ≤ c x) {Z₁ Z₂ : Finset α} (h₁ : Z₁ ⊆ X ∪ Y)
    (h₂ : Z₂ ⊆ X ∪ Y) {i : α} (hi : i ∈ Z₁ \ Z₂) (hiY : i ∈ Y) :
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
  have hmaxeq : ∀ (B : Finset α) (x : α), x ∈ B → (∀ y ∈ B, c y ≤ c x) →
      maxOr0 B c = c x := by
    intro B x hx hB
    exact le_antisymm (hup B _ (hc x) hB) (hle B x hx)
  have hiX' : i ∉ X := fun h => Finset.disjoint_left.mp hXY h hiY
  have hins : ∀ (S : Finset α) (z : α), z ∉ X → insert z S ∩ X = S ∩ X := by
    intro S z hz
    ext w
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨h | h, hw⟩
      · exact absurd (h ▸ hw) hz
      · exact ⟨h, hw⟩
    · rintro ⟨h, hw⟩
      exact ⟨Or.inr h, hw⟩
  have hera : ∀ (S : Finset α) (z : α), z ∉ X → S.erase z ∩ X = S ∩ X := by
    intro S z hz
    ext w
    simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, h⟩, hw⟩
      exact ⟨h, hw⟩
    · rintro ⟨h, hw⟩
      exact ⟨⟨fun e => hz (e ▸ hw), h⟩, hw⟩
  have hfa_eq : ∀ S : Finset α, fa X Y c S = (if Y ⊆ S then 0 else 1) * maxOr0 (S ∩ X) c :=
    fun S => rfl
  have hfle : ∀ S : Finset α, fa X Y c S ≤ maxOr0 (S ∩ X) c := by
    intro S
    rw [hfa_eq]
    split_ifs
    · rw [zero_mul]
      exact hnonneg _
    · rw [one_mul]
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
  have hfe1 : fa X Y c (Z₁.erase i) = maxOr0 (Z₁ ∩ X) c := by
    rw [hval1 (Z₁.erase i) i hiY (fun h => (Finset.mem_erase.mp h).1 rfl), hera Z₁ i hiX']
  have hfZ1 : fa X Y c Z₁ ≤ maxOr0 (Z₁ ∩ X) c := hfle Z₁
  have hfZ2 : fa X Y c Z₂ ≤ maxOr0 (Z₂ ∩ X) c := hfle Z₂
  obtain ⟨hiZ₁, hiZ₂⟩ := Finset.mem_sdiff.mp hi
  dsimp only [ExchangeAt]
  by_cases hP : Y ⊆ insert i Z₂
  · by_cases hY1 : Y ⊆ Z₁
    · have hf1 : fa X Y c Z₁ = 0 := hval0 Z₁ hY1
      by_cases hS2 : (Z₂ ∩ X).Nonempty
      · obtain ⟨x₂, hx₂, hx₂max⟩ := Finset.exists_max_image (Z₂ ∩ X) c hS2
        have ha₂ : maxOr0 (Z₂ ∩ X) c = c x₂ := hmaxeq _ x₂ hx₂ hx₂max
        have hx₂Z : x₂ ∈ Z₂ := (Finset.mem_inter.mp hx₂).1
        have hx₂X : x₂ ∈ X := (Finset.mem_inter.mp hx₂).2
        by_cases hx2 : x₂ ∈ Z₁
        · left
          have h1 : c x₂ ≤ maxOr0 (Z₁ ∩ X) c :=
            hle _ x₂ (Finset.mem_inter.mpr ⟨hx2, hx₂X⟩)
          rw [hf1, hfe1]
          linarith [hfnn (insert i Z₂)]
        · right
          refine ⟨x₂, Finset.mem_sdiff.mpr ⟨hx₂Z, hx2⟩, ?_⟩
          have hnotA : i ∉ insert x₂ (Z₁.erase i) := by
            intro h
            rcases Finset.mem_insert.mp h with e | h'
            · exact hiX' (e ▸ hx₂X)
            · exact (Finset.mem_erase.mp h').1 rfl
          have hA : fa X Y c (insert x₂ (Z₁.erase i)) =
              maxOr0 (insert x₂ (Z₁.erase i) ∩ X) c := hval1 _ i hiY hnotA
          have h1 : c x₂ ≤ maxOr0 (insert x₂ (Z₁.erase i) ∩ X) c :=
            hle _ x₂ (Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hx₂X⟩)
          rw [hf1, hA]
          linarith [hfnn (insert i (Z₂.erase x₂))]
      · have ha₂ : maxOr0 (Z₂ ∩ X) c = 0 := by
          unfold maxOr0
          rw [dif_neg hS2]
        left
        rw [hf1]
        linarith [hfnn (Z₁.erase i), hfnn (insert i Z₂)]
    · obtain ⟨y, hyY, hyZ1⟩ := Finset.not_subset.mp hY1
      have hyi : y ≠ i := fun e => hyZ1 (e ▸ hiZ₁)
      have hyZ2 : y ∈ Z₂ := (Finset.mem_insert.mp (hP hyY)).resolve_left hyi
      have hyX : y ∉ X := fun h => Finset.disjoint_left.mp hXY h hyY
      right
      refine ⟨y, Finset.mem_sdiff.mpr ⟨hyZ2, hyZ1⟩, ?_⟩
      have hF1 : fa X Y c Z₁ = maxOr0 (Z₁ ∩ X) c := hval1 Z₁ y hyY hyZ1
      have notin1 : i ∉ insert y (Z₁.erase i) := by
        intro h
        rcases Finset.mem_insert.mp h with e | h'
        · exact hyi e.symm
        · exact (Finset.mem_erase.mp h').1 rfl
      have notin2 : y ∉ insert i (Z₂.erase y) := by
        intro h
        rcases Finset.mem_insert.mp h with e | h'
        · exact hyi e
        · exact (Finset.mem_erase.mp h').1 rfl
      have hA : fa X Y c (insert y (Z₁.erase i)) = maxOr0 (Z₁ ∩ X) c := by
        rw [hval1 _ i hiY notin1, hins (Z₁.erase i) y hyX, hera Z₁ i hiX']
      have hB : fa X Y c (insert i (Z₂.erase y)) = maxOr0 (Z₂ ∩ X) c := by
        rw [hval1 _ y hyY notin2, hins (Z₂.erase y) i hiX', hera Z₂ y hyX]
      rw [hF1, hA, hB]
      linarith [hfZ2]
  · obtain ⟨y, hyY, hyN⟩ := Finset.not_subset.mp hP
    have hfI : fa X Y c (insert i Z₂) = maxOr0 (Z₂ ∩ X) c := by
      rw [hval1 _ y hyY hyN, hins Z₂ i hiX']
    left
    rw [hfe1, hfI]
    linarith [hfZ1, hfZ2]

end TriMarket.Pilot
