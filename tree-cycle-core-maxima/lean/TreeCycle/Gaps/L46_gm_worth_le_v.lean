import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-! # Lemma L46: `gm_worth_le_v` -/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- `v(S) ≥ 0` (empty matching) and a matching inside `S` has worth at most `v(S)`.

**Proof hint.** Both from `Finset.le_sup'` (`GMarket.v`) and membership in `gmatchingsIn` (`Finset.mem_filter`, `Finset.mem_powerset`, `Finset.subset_univ`); for `0 ≤ v S` use `P = ∅` (`gempty_mem`, `sum_empty`). -/
theorem gm_worth_le_v {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] (M : GMarket V J) :
    (∀ S, 0 ≤ M.v S) ∧ ∀ (P : Finset (V → J)) (S : Finset (V × J)), GIsMatching P →
      (∀ t ∈ P, gmembers t ⊆ S) → ∑ t ∈ P, M.worth t ≤ M.v S := by
  classical
  constructor
  · intro S
    have h := Finset.le_sup' (fun P => ∑ t ∈ P, M.worth t) (gempty_mem S)
    unfold GMarket.v
    simpa using h
  · intro P S hP hsub
    have hmem : P ∈ gmatchingsIn S := by
      unfold gmatchingsIn
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.subset_univ _, hP, hsub⟩
    unfold GMarket.v
    exact Finset.le_sup' (fun P => ∑ t ∈ P, M.worth t) hmem

end TriMarket.Gaps
