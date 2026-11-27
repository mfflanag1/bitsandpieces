import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L45_gm_sum_biUnion
import TreeCycle.Gaps.L46_gm_worth_le_v

/-!
# Gaps lemma L47: `gm_mem_core_iff`

Group: graph. Difficulty guess: medium. Uses: `gm_sum_biUnion` (L45_gm_sum_biUnion), `gm_worth_le_v` (L46_gm_worth_le_v).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L47_gm_mem_core_iff.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Lemma `lem:core` (paper l. 286–297) for a general sector graph.

**Proof hint.** Mirror `TriMarket.mem_core_iff` (`TreeCycle/TriMarket.lean`). (→) `p i ≥ v {i} ≥ 0`; for a team `t`, `worth t ≤ v (gmembers t) ≤ ∑_(gmembers t) p = gpay p t` (`gm_worth_le_v` with `P = {t}`, `GIsMatching` of a singleton is trivial, `gm_sum_biUnion`). (←) `Finset.sup'_le`: for a matching `P` inside `S`, `∑ worth ≤ ∑ gpay = ∑_(P.biUnion gmembers) p ≤ ∑_S p`. -/
theorem gm_mem_core_iff {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] (M : GMarket V J) (p : V × J → ℝ) :
    p ∈ M.core ↔ (∀ i, 0 ≤ p i) ∧ (∀ t, M.worth t ≤ gpay p t) ∧ ∑ i, p i = M.v univ := by
  classical
  constructor
  · intro hp
    obtain ⟨hsum, hS⟩ := hp
    have hnn : ∀ i, 0 ≤ p i := by
      intro i
      have h1 := hS {i}
      rw [Finset.sum_singleton] at h1
      linarith [(gm_worth_le_v M).1 {i}]
    refine ⟨hnn, fun t => ?_, hsum⟩
    have hsing : GIsMatching ({t} : Finset (V → J)) := by
      intro a ha b hb hab
      rw [Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    have hA := (gm_worth_le_v M).2 {t} (gmembers t) hsing
      (fun t' ht' => by rw [Finset.mem_singleton.1 ht'])
    rw [Finset.sum_singleton] at hA
    have hB := hS (gmembers t)
    rw [(gm_sum_biUnion p).1 t] at hB
    linarith
  · rintro ⟨h0, hw, hsum⟩
    refine ⟨hsum, fun S => ?_⟩
    unfold GMarket.v
    apply Finset.sup'_le
    intro P hP
    unfold gmatchingsIn at hP
    obtain ⟨_, hPm, hPS⟩ := Finset.mem_filter.1 hP
    calc ∑ t ∈ P, M.worth t ≤ ∑ t ∈ P, gpay p t := Finset.sum_le_sum fun t _ => hw t
      _ = ∑ i ∈ P.biUnion gmembers, p i := ((gm_sum_biUnion p).2 P hPm).symm
      _ ≤ ∑ i ∈ S, p i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.2 fun t ht => hPS t ht)
            fun i _ _ => h0 i

end TriMarket.Gaps
