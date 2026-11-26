import TreeCycle.Pilot.DefsSubsidy
import TreeCycle.Pilot.L27_sub_spec

/-!
# Pilot lemma L28: `sub_unmatched_card`

Group: subsidy. Difficulty guess: medium. Uses: `sub_spec` (L27_sub_spec).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L28_sub_unmatched_card.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `prop:family`: the `ℓ` special teams leave `3m - 3ℓ = 3(ℓ+1)` players unmatched (`k = ℓ + 1` per sector).

**Proof hint.** `Finset.card_sdiff` (biUnion ⊆ univ), `Finset.card_univ`, `Fintype.card_prod`, `Fintype.card_fin`:
`|univ| = 3(2ℓ+1)`. `Finset.card_biUnion` with disjointness from `disjoint_members` and
`(sub_spec ℓ).1`; each `members t` has 3 elements (`members` is `{(0,_),(1,_),(2,_)}` with distinct
sectors; `Finset.card_insert_of_not_mem`/`decide`). `|Psp ℓ| = ℓ` (`Finset.card_image_of_injective`).
So `3(2ℓ+1) - 3ℓ = 3(ℓ+1)`; `omega`. -/
theorem sub_unmatched_card (ℓ : ℕ) : (univ \ (Psp ℓ).biUnion members).card = 3 * (ℓ + 1) := by
  have hinj : Function.Injective (spec ℓ) := fun a b h => Fin.ext (congrArg (fun t => t.1.val) h)
  have hcard3 : ∀ t : Team (Fin (2 * ℓ + 1)), (members t).card = 3 := by
    intro t
    simp [members]
  have hdisj : ∀ t ∈ Psp ℓ, ∀ t' ∈ Psp ℓ, t ≠ t' → Disjoint (members t) (members t') := by
    intro t ht t' ht' hne
    obtain ⟨h1, h2, h3⟩ := (sub_spec ℓ).1 t ht t' ht' hne
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [members, Finset.mem_insert, Finset.mem_singleton] at hp hp'
    rcases hp with rfl | rfl | rfl <;> rcases hp' with h | h | h <;>
      simp only [Prod.mk.injEq] at h <;>
      first | exact h1 h.2 | exact h2 h.2 | exact h3 h.2 | exact absurd h.1 (by decide)
  have hU : ((Psp ℓ).biUnion members).card = 3 * ℓ := by
    rw [Finset.card_biUnion hdisj]
    simp only [hcard3, Finset.sum_const, smul_eq_mul]
    rw [Psp, Finset.card_image_of_injective _ hinj]
    simp [Finset.card_univ] <;> ring
  have hc := Finset.card_sdiff_add_card_eq_card (subset_univ ((Psp ℓ).biUnion members))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hU] at hc
  omega


end TriMarket.Pilot
