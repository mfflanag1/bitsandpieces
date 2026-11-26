import TreeCycle.Pilot.DefsSubsidy

/-!
# Pilot lemma L30: `sub_worth_cases`

Group: subsidy. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L30_sub_worth_cases.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `prop:family`, 'Coverage': a team of worth above 1 is diagonal or contains a positive off-diagonal pair, and such a pair is two labels of a special team.

**Proof hint.** If an off-diagonal entry of `A`, `B` or `C` at `t` is positive, its defining `∃ s` gives the
third disjunct directly. Otherwise worth = number of equalities among `i = j`, `i = k`, `j = k`;
two of them give `i = j = k` (second disjunct), at most one gives worth ≤ 1.
`unfold Market.worth Msub subA subB subC; split_ifs` and handle branches. -/
theorem sub_worth_cases (ℓ : ℕ) (t : Team (Fin (2 * ℓ + 1))) :
    (Msub ℓ).worth t ≤ 1 ∨ (∃ j, t = (j, j, j)) ∨
      ∃ s : Fin ℓ, (t.1 = (spec ℓ s).1 ∧ t.2.1 = (spec ℓ s).2.1) ∨
        (t.1 = (spec ℓ s).1 ∧ t.2.2 = (spec ℓ s).2.2) ∨
          (t.2.1 = (spec ℓ s).2.1 ∧ t.2.2 = (spec ℓ s).2.2) := by
  by_cases hA : ∃ s : Fin ℓ, (spec ℓ s).1 = t.1 ∧ (spec ℓ s).2.1 = t.2.1
  · obtain ⟨s, h1, h2⟩ := hA
    exact Or.inr (Or.inr ⟨s, Or.inl ⟨h1.symm, h2.symm⟩⟩)
  by_cases hB : ∃ s : Fin ℓ, (spec ℓ s).1 = t.1 ∧ (spec ℓ s).2.2 = t.2.2
  · obtain ⟨s, h1, h2⟩ := hB
    exact Or.inr (Or.inr ⟨s, Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)⟩)
  by_cases hC : ∃ s : Fin ℓ, (spec ℓ s).2.1 = t.2.1 ∧ (spec ℓ s).2.2 = t.2.2
  · obtain ⟨s, h1, h2⟩ := hC
    exact Or.inr (Or.inr ⟨s, Or.inr (Or.inr ⟨h1.symm, h2.symm⟩)⟩)
  simp only [Msub, Market.worth, subA, subB, subC, hA, hB, hC, ↓reduceIte]
  by_cases f1 : t.1 = t.2.1 <;> by_cases f2 : t.1 = t.2.2 <;> by_cases f3 : t.2.1 = t.2.2
  · right; left; exact ⟨t.1, Prod.ext rfl (Prod.ext f1.symm f2.symm)⟩
  · exact absurd (f1.symm.trans f2) f3
  · exact absurd (f1.trans f3) f2
  · left; rw [if_pos f1, if_neg f2, if_neg f3]; norm_num
  · exact absurd (f2.trans f3.symm) f1
  · left; rw [if_neg f1, if_pos f2, if_neg f3]; norm_num
  · left; rw [if_neg f1, if_neg f2, if_pos f3]; norm_num
  · left; rw [if_neg f1, if_neg f2, if_neg f3]; norm_num
