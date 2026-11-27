import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L18_vR_eq
import TreeCycle.Gaps.L20_sum_biUnion_membersR

/-!
# Gaps lemma L21: `mem_coreR_iff`

Group: realtri. Difficulty guess: medium. Uses: `vR_eq` (L18_vR_eq), `sum_biUnion_membersR` (L20_sum_biUnion_membersR).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L21_mem_coreR_iff.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

private lemma sum_members_R {J : Type*} [Fintype J] [DecidableEq J] (p : Player J → ℝ)
    (t : Team J) : ∑ i ∈ members t, p i = payR p t := by
  unfold members payR
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  ring

/-- Lemma `lem:core` over `ℝ` (paper l. 286–297): core allocations are the nonnegative vectors with total `T` that cover every team.

**Proof hint.** Rewrite `vR_eq` everywhere. (→) singletons: `v {i} ≥ 0` (`TriMarket.v_nonneg`, cast); team `t`: `(worth t : ℝ) ≤ v (members t)` from `TriMarket.matching_worth_le_v` with `P = {t}` (cast), and `∑_(members t) p = payR p t` (`sum_biUnion_membersR` with `P = {t}`, or directly). (←) for `S`, `Finset.sup'_le`: for a matching `P` inside `S`, `∑ (worth : ℝ) ≤ ∑ payR p t = ∑_(P.biUnion members) p ≤ ∑_S p` (`sum_biUnion_membersR`, `Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.biUnion_subset`); unfold `matchingsIn` with `Finset.mem_filter`. It may be easier to prove `M.vR S ≤ ∑_S p` directly from `Market.vR` (`Finset.sup'_le`) and only use `vR_eq` for the total. -/
theorem mem_coreR_iff {J : Type*} [Fintype J] [DecidableEq J] (M : Market J)
    (p : Player J → ℝ) :
    p ∈ M.coreR ↔ (∀ i, 0 ≤ p i) ∧ (∀ t, (M.worth t : ℝ) ≤ payR p t) ∧
      ∑ i, p i = (M.v univ : ℝ) := by
  unfold Market.coreR coreOf
  constructor
  · rintro ⟨htot, hS⟩
    refine ⟨fun i => ?_, fun t => ?_, ?_⟩
    · have h := hS {i}
      simp only [Finset.sum_singleton] at h
      rw [vR_eq] at h
      have h0 : (0 : ℝ) ≤ (M.v {i} : ℝ) := by exact_mod_cast v_nonneg M _
      linarith
    · have h1 := matching_worth_le_v M (P := {t}) (by simp [IsMatching]) (S := members t)
        (by simp)
      simp only [Finset.sum_singleton] at h1
      have h1' : (M.worth t : ℝ) ≤ (M.v (members t) : ℝ) := by exact_mod_cast h1
      have h2 := hS (members t)
      rw [vR_eq, sum_members_R] at h2
      linarith
    · rw [vR_eq] at htot
      exact htot
  · rintro ⟨h0, ht, htot⟩
    refine ⟨by rw [vR_eq]; exact htot, fun S => ?_⟩
    unfold Market.vR
    apply Finset.sup'_le
    intro P hP
    simp only [matchingsIn, Finset.mem_filter, Finset.mem_powerset] at hP
    obtain ⟨-, hPm, hS⟩ := hP
    calc ∑ t ∈ P, (M.worth t : ℝ) ≤ ∑ t ∈ P, payR p t :=
          Finset.sum_le_sum fun t _ => ht t
      _ = ∑ i ∈ P.biUnion members, p i := (sum_biUnion_membersR hPm p).symm
      _ ≤ ∑ i ∈ S, p i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hS)
            fun i _ _ => h0 i

end TriMarket.Gaps
