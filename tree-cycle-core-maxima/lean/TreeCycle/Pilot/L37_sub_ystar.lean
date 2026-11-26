import TreeCycle.Pilot.DefsSubsidy
import TreeCycle.Pilot.L27_sub_spec
import TreeCycle.Pilot.L29_sub_worth_le_three

/-!
# Pilot lemma L37: `sub_ystar`

Group: subsidy. Difficulty guess: medium. Uses: `sub_spec` (L27_sub_spec), `sub_worth_le_three` (L29_sub_worth_le_three).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L37_sub_ystar.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `prop:family`: paying 1 to everybody and 2 more to the sector-1 player of each special team is feasible in (`eq:subsidy`) (floors `H_i/3 = 1`) and costs `3m + 2ℓ`.

**Proof hint.** Floors: `ystar ≥ 1 = 3/3`. Coverage: if `t ∈ Psp ℓ`, `t = spec ℓ s`, its sector-1 label is
`(spec ℓ s).1` so it receives `3 + 1 + 1 = 5 = worth` (`sub_spec`); otherwise worth ≤ 3
(`sub_worth_le_three`) and every player gets ≥ 1. Total: `Fintype.sum_prod_type`; the extra 2 is
paid at `ℓ` players (labels `0..ℓ-1` of sector 0: `#{j | ∃ s, (spec ℓ s).1 = j} = ℓ`, via
`Finset.card_image_of_injective` or `Finset.filter` on `j.val < ℓ`). -/
theorem sub_ystar (ℓ : ℕ) :
    SubsidyFeasible (Msub ℓ) (fun _ => 3) (ystar ℓ) ∧
      ∑ i, ystar ℓ i = 3 * (2 * (ℓ : ℚ) + 1) + 2 * ℓ := by
  have hy1 : ∀ i, 1 ≤ ystar ℓ i := fun i => by
    unfold ystar
    split_ifs <;> norm_num
  have hinj : Function.Injective (fun s : Fin ℓ => (spec ℓ s).1) := by
    intro a b h
    have h' := congrArg Fin.val h
    simp [spec] at h'
    exact Fin.ext h'
  have hcnt : ∑ j : Fin (2 * ℓ + 1), (if ∃ s : Fin ℓ, (spec ℓ s).1 = j then (2 : ℚ) else 0)
      = 2 * ℓ := by
    have hmem : ∀ j : Fin (2 * ℓ + 1), (∃ s : Fin ℓ, (spec ℓ s).1 = j) ↔
        j ∈ (univ.image fun s : Fin ℓ => (spec ℓ s).1) := by
      intro j
      simp [eq_comm]
    simp only [hmem]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    rw [nsmul_eq_mul]
    ring
  refine ⟨⟨fun i => ?_, fun t => ?_⟩, ?_⟩
  · show (3 : ℚ) / 3 ≤ ystar ℓ i
    linarith [hy1 i]
  · by_cases ht : t ∈ Psp ℓ
    · unfold Psp at ht
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp ht
      rw [(sub_spec ℓ).2.1 s]
      have hb : ∃ s' : Fin ℓ, (spec ℓ s').1 = (spec ℓ s).1 := ⟨s, rfl⟩
      have e0 : ystar ℓ (0, (spec ℓ s).1) = 3 := by
        unfold ystar
        simp [hb]
        norm_num
      have e1 : ystar ℓ (1, (spec ℓ s).2.1) = 1 := by
        unfold ystar
        simp
      have e2 : ystar ℓ (2, (spec ℓ s).2.2) = 1 := by
        unfold ystar
        simp
      unfold pay
      rw [e0, e1, e2]
      norm_num
    · have := sub_worth_le_three ℓ t ht
      unfold pay
      linarith [hy1 (0, t.1), hy1 (1, t.2.1), hy1 (2, t.2.2)]
  · rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp [ystar, Finset.sum_add_distrib, hcnt]
    ring

end TriMarket.Pilot
