import TreeCycle.Pilot.DefsSubsidy
import TreeCycle.Pilot.L01_diag_facts
import TreeCycle.Pilot.L02_diag_tight
import TreeCycle.Pilot.L35_sub_T_eq
import TreeCycle.Pilot.L31_sub_colWit_covers
import TreeCycle.Pilot.L32_sub_colWit_total
import TreeCycle.Pilot.L34_sub_good_exists

/-!
# Pilot lemma L36: `sub_core_max`

Group: subsidy. Difficulty guess: medium. Uses: `diag_facts` (L01_diag_facts), `diag_tight` (L02_diag_tight), `sub_T_eq` (L35_sub_T_eq), `sub_colWit_covers` (L31_sub_colWit_covers), `sub_colWit_total` (L32_sub_colWit_total), `sub_good_exists` (L34_sub_good_exists).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L36_sub_core_max.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proposition `prop:family`: `H_i = 3` for every player (attained by a colouring witness; at most 3 by tightness of the diagonal team).

**Proof hint.** Attainment: `obtain ⟨a₀, r⟩ := i`; `sub_good_exists ℓ a₀ r` gives `κ` with `κ r = a₀`; then
`colWit ℓ κ a₀ ∈ core` by `mem_core_of_cover _ (sub_T_eq ℓ) (sub_colWit_covers hκ a₀)
(sub_colWit_total ..).1` and it pays 3 (`(sub_colWit_total ..).2 r hr`). Upper bound: by
`diag_tight` (with `hT` from `sub_T_eq` and the diagonal worth sum `3(2ℓ+1)`),
`p(0,r) + p(1,r) + p(2,r) = 3`; the other two are ≥ 0 (`((mem_core_iff _ p).mp hp).1.1`);
`fin_cases a₀` and `simp [pay]`, `linarith`. -/
theorem sub_core_max (ℓ : ℕ) (i : Player (Fin (2 * ℓ + 1))) : IsCoreMax (Msub ℓ) i 3 := by
  obtain ⟨a₀, r⟩ := i
  have h3 : ∀ j : Fin (2 * ℓ + 1), (Msub ℓ).worth (j, j, j) = 3 := by
    intro j
    simp [Market.worth, Msub, subA, subB, subC]
    norm_num
  have hworth : ∑ j : Fin (2 * ℓ + 1), (Msub ℓ).worth (j, j, j) = 3 * (2 * (ℓ : ℚ) + 1) := by
    simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hT : (Msub ℓ).v univ = ∑ j : Fin (2 * ℓ + 1), (Msub ℓ).worth (j, j, j) := by
    rw [hworth]; exact sub_T_eq ℓ
  refine ⟨?_, ?_⟩
  · obtain ⟨κ, hκ, hκr⟩ := sub_good_exists ℓ a₀ r
    exact ⟨colWit ℓ κ a₀,
      mem_core_of_cover (Msub ℓ) (sub_T_eq ℓ) (sub_colWit_covers hκ a₀) (sub_colWit_total ℓ κ a₀).1,
      (sub_colWit_total ℓ κ a₀).2 r hκr⟩
  · intro p hp
    have hd := diag_tight (Msub ℓ) hT hp r
    have hnn := ((mem_core_iff _ p).mp hp).1.1
    have key : p (0, r) + p (1, r) + p (2, r) = 3 := by
      have := hd.trans (h3 r)
      exact this
    have h0 := hnn (0, r)
    have h1 := hnn (1, r)
    have h2 := hnn (2, r)
    fin_cases a₀
    · show p (0, r) ≤ 3
      linarith
    · show p (1, r) ≤ 3
      linarith
    · show p (2, r) ≤ 3
      linarith

end TriMarket.Pilot
