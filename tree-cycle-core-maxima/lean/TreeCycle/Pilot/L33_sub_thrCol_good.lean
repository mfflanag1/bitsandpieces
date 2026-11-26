import TreeCycle.Pilot.DefsSubsidy

/-!
# Pilot lemma L33: `sub_thrCol_good`

Group: subsidy. Difficulty guess: hard. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L33_sub_thrCol_good.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof device for `prop:family` ('Core allocations'): the threshold colouring `thrCol ℓ c` is good, and stays good when a free label is recoloured arbitrarily.

**Proof hint.** Fix `s : Fin ℓ`, `spec ℓ s = (s, ℓ+s, e3 ℓ s)`. In `thrCol ℓ c`: label `ℓ+s` gets 1 (own);
if `c ≤ s`, label `s` gets 0 (own); if `s < c`, `e3 ℓ s` gets 2 (own: it is `2ℓ`, or `s-1 < c`).
So `thrCol` gives two own-coloured labels in every special team. The recoloured label `r` breaks
none of them: if `r + 1 = c` (`1 ≤ c`), `r` is in `e_(c-1)` (sector 1, unused there) and `e_c`
(sector 3, unused because `c ≤ c`); if `r = ℓ + c` (`c < ℓ`), `e_c` uses labels `c` and `e3 ℓ c`;
if `r = 2ℓ` and `c = 0`, `e_0` uses labels `0` and `ℓ`. Proof: `intro s`, unfold
`spec thrCol e3 FreeLabel`, case on `c ≤ s.val` and on the disjunct of `hr`; decide the `if`s by
`Fin.ext_iff`/`omega` (`simp only [Fin.ext_iff]`, `split_ifs`, `omega`). -/
theorem sub_thrCol_good {ℓ c : ℕ} (hc : c ≤ ℓ) {r : Fin (2 * ℓ + 1)} (hr : FreeLabel ℓ c r)
    (a₀ : Fin 3) : GoodColouring ℓ (fun j => if j = r then a₀ else thrCol ℓ c j) := by
  unfold GoodColouring FreeLabel at *
  intro s
  have hs := s.isLt
  have hT1 : ∀ j : Fin (2 * ℓ + 1), j.val = ℓ + s.val → thrCol ℓ c j = 1 := by
    intro j hj
    unfold thrCol
    split_ifs <;> first | rfl | (exfalso; omega)
  have hT0 : ∀ j : Fin (2 * ℓ + 1), j.val = s.val → c ≤ s.val → thrCol ℓ c j = 0 := by
    intro j hj hcs
    unfold thrCol
    split_ifs <;> first | rfl | (exfalso; omega)
  have hT2 : ∀ j : Fin (2 * ℓ + 1), j.val = e3 ℓ s.val → s.val ≤ c → thrCol ℓ c j = 2 := by
    intro j hj hsc
    unfold thrCol
    unfold e3 at hj
    split_ifs at hj ⊢ <;> first | rfl | (exfalso; omega)
  dsimp only
  by_cases hcs : c ≤ s.val
  · by_cases hrS2 : r.val = ℓ + s.val
    · have hceq : c = s.val := by omega
      have n1 : (spec ℓ s).1 ≠ r := fun h => by
        have h' : s.val = r.val := congrArg Fin.val h
        omega
      have n3 : (spec ℓ s).2.2 ≠ r := fun h => by
        have h' : e3 ℓ s.val = r.val := congrArg Fin.val h
        unfold e3 at h'
        split_ifs at h' <;> omega
      right; left
      rw [if_neg n1, if_neg n3]
      exact ⟨hT0 (spec ℓ s).1 rfl hcs, hT2 (spec ℓ s).2.2 rfl (by omega)⟩
    · have n1 : (spec ℓ s).1 ≠ r := fun h => by
        have h' : s.val = r.val := congrArg Fin.val h
        omega
      have n2 : (spec ℓ s).2.1 ≠ r := fun h => by
        have h' : ℓ + s.val = r.val := congrArg Fin.val h
        exact hrS2 h'.symm
      left
      rw [if_neg n1, if_neg n2]
      exact ⟨hT0 (spec ℓ s).1 rfl hcs, hT1 (spec ℓ s).2.1 rfl⟩
  · have n2 : (spec ℓ s).2.1 ≠ r := fun h => by
      have h' : ℓ + s.val = r.val := congrArg Fin.val h
      omega
    have n3 : (spec ℓ s).2.2 ≠ r := fun h => by
      have h' : e3 ℓ s.val = r.val := congrArg Fin.val h
      unfold e3 at h'
      split_ifs at h' <;> omega
    right; right
    rw [if_neg n2, if_neg n3]
    exact ⟨hT1 (spec ℓ s).2.1 rfl, hT2 (spec ℓ s).2.2 rfl (by omega)⟩

end TriMarket.Pilot
