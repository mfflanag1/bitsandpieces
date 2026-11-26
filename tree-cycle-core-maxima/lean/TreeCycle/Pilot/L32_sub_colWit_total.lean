import TreeCycle.Pilot.DefsSubsidy

/-!
# Pilot lemma L32: `sub_colWit_total`

Group: subsidy. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L32_sub_colWit_total.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `prop:family`: the colouring witness pays every diagonal team `1 + 2 = 3`, has total `3m`, and pays `3` to `(a₀, r)` when `κ(r) = a₀`.

**Proof hint.** `Fintype.sum_prod_type`, `Finset.sum_comm`, `Fin.sum_univ_three`: for each label `j`,
`Σ_a colWit (a, j) = 1 + 2` because exactly one `a` equals `a₀` and exactly one equals `κ j`
(`fin_cases a₀ <;> (generalize κ j = c; fin_cases c) <;> simp [colWit]`). Then
`Finset.sum_const`, `card_fin`; `push_cast; ring`. The second part: `simp [colWit, h]`; `norm_num`. -/
theorem sub_colWit_total (ℓ : ℕ) (κ : Fin (2 * ℓ + 1) → Fin 3) (a₀ : Fin 3) :
    ∑ i, colWit ℓ κ a₀ i = 3 * (2 * (ℓ : ℚ) + 1) ∧
      ∀ r, κ r = a₀ → colWit ℓ κ a₀ (a₀, r) = 3 := by
  constructor
  · rw [Fintype.sum_prod_type_right]
    have hj : ∀ j : Fin (2 * ℓ + 1), ∑ a : Fin 3, colWit ℓ κ a₀ (a, j) = 3 := by
      intro j
      simp only [colWit]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
      norm_num
    simp only [hj]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  · intro r hr
    simp [colWit, hr]
    norm_num

end TriMarket.Pilot
