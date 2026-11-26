import TreeCycle.Pilot.DefsCommon

/-!
# Pilot lemma L01: `diag_facts`

Group: common. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L01_diag_facts.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Basic facts on the diagonal matching: the total payoff is the sum of the diagonal team payoffs, the diagonal is a matching, and its worth is the sum of the diagonal worths.

**Proof hint.** (1) `Fintype.sum_prod_type`, `Fin.sum_univ_three`, `Finset.sum_add_distrib`, then `unfold pay; ring`
(or `simp [Fintype.sum_prod_type, Fin.sum_univ_three, pay, Finset.sum_add_distrib]`).
(2) `unfold IsMatching diag`; elements of `univ.image` are `(j,j,j)`; distinct ones differ in every
coordinate (`simp` with `Finset.mem_image`, `Prod.ext_iff`).
(3) `Finset.sum_image` with injectivity of `j ↦ (j,j,j)` (`Prod.mk.inj_iff`). -/
theorem diag_facts {J : Type*} [Fintype J] [DecidableEq J] (M : Market J)
    (p : Player J → ℚ) :
    (∑ i, p i = ∑ j, pay p (j, j, j)) ∧ IsMatching (diag J) ∧
      ∑ t ∈ diag J, M.worth t = ∑ j, M.worth (j, j, j) := by
  have hinj : Function.Injective fun j : J => (j, j, j) := fun a b h => (Prod.mk.inj h).1
  refine ⟨?_, ?_, ?_⟩
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_three, pay, Finset.sum_add_distrib]
  · intro t ht t' ht' hne
    simp only [diag, Finset.mem_image, Finset.mem_univ, true_and] at ht ht'
    obtain ⟨a, rfl⟩ := ht
    obtain ⟨b, rfl⟩ := ht'
    have hab : a ≠ b := fun h => hne (h ▸ rfl)
    exact ⟨hab, hab, hab⟩
  · exact Finset.sum_image fun a _ b _ h => hinj h

end TriMarket.Pilot
