import TreeCycle.Pilot.DefsSubsidy
import TreeCycle.Pilot.L27_sub_spec
import TreeCycle.Pilot.L29_sub_worth_le_three
import TreeCycle.Pilot.L30_sub_worth_cases

/-!
# Pilot lemma L31: `sub_colWit_covers`

Group: subsidy. Difficulty guess: hard. Uses: `sub_spec` (L27_sub_spec), `sub_worth_le_three` (L29_sub_worth_le_three), `sub_worth_cases` (L30_sub_worth_cases).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L31_sub_colWit_covers.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `prop:family`, 'Coverage': the colouring witness (`eq:colorwitness`) covers every team.

**Proof hint.** Nonnegativity is clear (`simp [colWit]; split_ifs <;> norm_num`). For a team `t = (i,j,k)`:
`pay = 1 + 2·#{own-coloured}`, where own-coloured means `κ i = 0`, `κ j = 1`, `κ k = 2`
(exactly one of the three players is in sector `a₀`; `fin_cases a₀`).
(i) `t ∈ Psp ℓ`, `t = spec ℓ s`: worth 5 (`sub_spec`), and `hκ s` gives two own-coloured labels,
pay ≥ 5. (ii) `t = (j,j,j)`: worth 3, and `κ j` is one sector, pay = 3.
(iii) otherwise worth ≤ 3 (`sub_worth_le_three`); by `sub_worth_cases` either worth ≤ 1 ≤ pay or
`t` shares two coordinates with some `spec ℓ s`; among the three labels of `spec ℓ s` at least two
are own-coloured (`hκ s`), so one of the two shared ones is, and pay ≥ 3. -/
theorem sub_colWit_covers {ℓ : ℕ} {κ : Fin (2 * ℓ + 1) → Fin 3} (hκ : GoodColouring ℓ κ)
    (a₀ : Fin 3) : (Msub ℓ).Covers (colWit ℓ κ a₀) := by
  have hk : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hid : ∀ a b c : Fin (2 * ℓ + 1), pay (colWit ℓ κ a₀) (a, b, c) =
      1 + 2 * ((if κ a = 0 then (1:ℚ) else 0) + (if κ b = 1 then 1 else 0) +
        (if κ c = 2 then 1 else 0)) := by
    intro a b c
    rcases hk a₀ with rfl | rfl | rfl <;> simp [pay, colWit] <;> split_ifs <;> norm_num
  have hS0 : ∀ a b c : Fin (2 * ℓ + 1), (0:ℚ) ≤ (if κ a = 0 then (1:ℚ) else 0) +
      (if κ b = 1 then 1 else 0) + (if κ c = 2 then 1 else 0) := by
    intro a b c
    split_ifs <;> norm_num
  unfold Market.Covers
  refine ⟨fun i => ?_, ?_⟩
  · simp only [colWit]
    split_ifs <;> norm_num
  rintro ⟨a, b, c⟩
  rw [hid]
  by_cases hP : (a, b, c) ∈ Psp ℓ
  · obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hP
    have hw : (Msub ℓ).worth (a, b, c) = 5 := by
      rw [← hs]
      exact (sub_spec ℓ).2.1 s
    have ha : (spec ℓ s).1 = a := congrArg (fun x => x.1) hs
    have hb : (spec ℓ s).2.1 = b := congrArg (fun x => x.2.1) hs
    have hc : (spec ℓ s).2.2 = c := congrArg (fun x => x.2.2) hs
    rw [hw]
    subst ha hb hc
    rcases hκ s with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
      simp only [g1, g2, ↓reduceIte] <;> split_ifs <;> norm_num
  · have hW3 := sub_worth_le_three ℓ (a, b, c) hP
    by_cases hW : (Msub ℓ).worth (a, b, c) ≤ 1
    · linarith [hS0 a b c]
    · have hS1 : (1:ℚ) ≤ (if κ a = 0 then (1:ℚ) else 0) + (if κ b = 1 then 1 else 0) +
          (if κ c = 2 then 1 else 0) := by
        rcases sub_worth_cases ℓ (a, b, c) with h | ⟨j, hj⟩ | ⟨s, h | h | h⟩
        · exact absurd h hW
        · have e1 : a = j := congrArg (fun x => x.1) hj
          have e2 : b = j := congrArg (fun x => x.2.1) hj
          have e3 : c = j := congrArg (fun x => x.2.2) hj
          rcases hk (κ j) with h0 | h0 | h0 <;> simp [h0, e1, e2, e3]
        · have ea : a = (spec ℓ s).1 := h.1
          have eb : b = (spec ℓ s).2.1 := h.2
          subst ea eb
          rcases hκ s with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
            simp only [g1, g2, ↓reduceIte] <;> split_ifs <;> norm_num
        · have ea : a = (spec ℓ s).1 := h.1
          have ec : c = (spec ℓ s).2.2 := h.2
          subst ea ec
          rcases hκ s with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
            simp only [g1, g2, ↓reduceIte] <;> split_ifs <;> norm_num
        · have eb : b = (spec ℓ s).2.1 := h.1
          have ec : c = (spec ℓ s).2.2 := h.2
          subst eb ec
          rcases hκ s with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
            simp only [g1, g2, ↓reduceIte] <;> split_ifs <;> norm_num
      linarith


end TriMarket.Pilot
