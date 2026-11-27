import TreeCycle.Pilot.DefsTriangle

/-!
# Pilot lemma L08: `tri_diag`

-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Diagonal teams: worth 1 for weak and 4 for strong labels, the allocation pays each exactly its worth, and the diagonal matching has worth `(2q+1) + 4q = 6q+1`.

**Proof hint.** (1) `rcases t with s | k | k`; `simp [pay, alloc, Params.o, Market.worth, Mq, triA, triB, triC]`;
`ring`. (2) `Fintype.sum_sum_type` twice splits the sum over `Fin (q+1) ⊕ Fin q ⊕ Fin q`;
the three sums are `(q+1)·1`, `q·4`, `q·1` (`simp [Market.worth, Mq, triA, triB, triC]`,
`Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`); `push_cast; ring`. -/
theorem tri_diag (q : ℕ) :
    (∀ (π : Params) (t : Lab q), pay (alloc q π) (t, t, t) = (Mq q).worth (t, t, t)) ∧
      ∑ t : Lab q, (Mq q).worth (t, t, t) = 6 * (q : ℚ) + 1 := by
  refine ⟨fun π t => ?_, ?_⟩
  · rcases t with s | k | k <;>
      simp [pay, alloc, Params.o, Market.worth, Mq, triA, triB, triC] <;> ring
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [Market.worth, Mq, triA, triB, triC, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin] <;> ring

end TriMarket.Pilot
