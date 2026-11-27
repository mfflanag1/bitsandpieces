import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L45: `gm_sum_biUnion`

Group: graph. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L45_gm_sum_biUnion.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Sums over the players of a team and of a matching (general sector graph).

**Proof hint.** (1) `gmembers t = univ.image (fun u => (u, t u))` with an injective map (`Prod.ext_iff`): `Finset.sum_image`. (2) `Finset.sum_biUnion`: for distinct `t, t' ∈ P` the member sets are disjoint because `t u ≠ t' u` for every `u` (`Finset.disjoint_left`, `Finset.mem_image`); then (1). -/
theorem gm_sum_biUnion {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] (p : V × J → ℝ) :
    (∀ t : V → J, ∑ i ∈ gmembers t, p i = gpay p t) ∧
      ∀ P : Finset (V → J), GIsMatching P →
        ∑ i ∈ P.biUnion gmembers, p i = ∑ t ∈ P, gpay p t := by
  have h1 : ∀ t : V → J, ∑ i ∈ gmembers t, p i = gpay p t := by
    intro t
    unfold gmembers gpay
    rw [Finset.sum_image]
    intro x _ y _ h
    exact congrArg Prod.fst h
  refine ⟨h1, fun P hP => ?_⟩
  rw [Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun t _ => h1 t
  · intro t ht t' ht' htt'
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    simp only [gmembers, Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨u', hu'⟩ := hx'
    have hu2 : u' = u := congrArg Prod.fst hu'
    rw [hu2] at hu'
    exact hP t ht t' ht' htt' u (congrArg Prod.snd hu').symm

end TriMarket.Gaps
