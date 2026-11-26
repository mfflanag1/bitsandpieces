import TreeCycle.Pilot.DefsSubsidy
import TreeCycle.Pilot.L01_diag_facts
import TreeCycle.Pilot.L31_sub_colWit_covers
import TreeCycle.Pilot.L32_sub_colWit_total
import TreeCycle.Pilot.L34_sub_good_exists

/-!
# Pilot lemma L35: `sub_T_eq`

Group: subsidy. Difficulty guess: easy. Uses: `diag_facts` (L01_diag_facts), `sub_colWit_covers` (L31_sub_colWit_covers), `sub_colWit_total` (L32_sub_colWit_total), `sub_good_exists` (L34_sub_good_exists).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L35_sub_T_eq.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proposition `prop:family`: `T = 3(2ℓ+1)`.

**Proof hint.** Pick a good colouring `κ` (`sub_good_exists ℓ 0 0`), the cover `colWit ℓ κ 0`
(`sub_colWit_covers`) of total `3(2ℓ+1)` (`sub_colWit_total`) and the diagonal matching
(`diag_facts`), whose worth is `Σ_j worth (j,j,j) = (2ℓ+1)·3` (each diagonal team has worth
`1+1+1`: `simp [Market.worth, Msub, subA, subB, subC]`, `Finset.sum_const`, `card_fin`). Then
`(v_univ_eq_of_cover _ hcov hdiag htot hworth).1`. -/
theorem sub_T_eq (ℓ : ℕ) : (Msub ℓ).v univ = 3 * (2 * (ℓ : ℚ) + 1) := by
  obtain ⟨κ, hκ, -⟩ := sub_good_exists ℓ 0 0
  have h3 : ∀ j : Fin (2 * ℓ + 1), (Msub ℓ).worth (j, j, j) = 3 := by
    intro j
    simp [Market.worth, Msub, subA, subB, subC]
    norm_num
  have hworth : ∑ j : Fin (2 * ℓ + 1), (Msub ℓ).worth (j, j, j) = 3 * (2 * (ℓ : ℚ) + 1) := by
    simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  obtain ⟨htot, -⟩ := sub_colWit_total ℓ κ 0
  obtain ⟨hdef, hmatch, hw⟩ := diag_facts (Msub ℓ) (colWit ℓ κ 0)
  exact (v_univ_eq_of_cover _ (sub_colWit_covers hκ 0) hmatch htot (hw.trans hworth)).1

end TriMarket.Pilot
