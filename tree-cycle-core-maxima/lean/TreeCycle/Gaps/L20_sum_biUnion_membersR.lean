import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-! # Lemma L20: `sum_biUnion_membersR` -/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Real copy of `TriMarket.sum_biUnion_members`.

**Proof hint.** Copy the proof of `TriMarket.sum_biUnion_members` (`TreeCycle/TriMarket.lean`): `Finset.sum_biUnion` with `TriMarket.disjoint_members`, and the real copy of `sum_members` (`unfold members payR`, `Finset.sum_insert`, `Finset.sum_singleton`, `ring`) as a helper. -/
theorem sum_biUnion_membersR {J : Type*} [Fintype J] [DecidableEq J] {P : Finset (Team J)}
    (hP : IsMatching P) (p : Player J → ℝ) :
    ∑ i ∈ P.biUnion members, p i = ∑ t ∈ P, payR p t := by
  have hpay : ∀ t : Team J, ∑ i ∈ members t, p i = payR p t := by
    intro t
    unfold members payR
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    ring
  rw [Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun t _ => hpay t
  · intro t ht t' ht' hne
    exact disjoint_members (hP t ht t' ht' hne)

end TriMarket.Gaps
