import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L45_gm_sum_biUnion
import TreeCycle.Gaps.L46_gm_worth_le_v
import TreeCycle.Gaps.L47_gm_mem_core_iff

/-!
# Gaps lemma L48: `gm_v_univ_eq_of_cover`

Group: graph. Difficulty guess: easy. Uses: `gm_sum_biUnion` (L45_gm_sum_biUnion), `gm_worth_le_v` (L46_gm_worth_le_v), `gm_mem_core_iff` (L47_gm_mem_core_iff).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L48_gm_v_univ_eq_of_cover.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- A nonnegative cover of total `W` and a matching of worth `W` pin `T = W` and put the cover in the core.

**Proof hint.** Mirror `TriMarket.v_univ_eq_of_cover`: `v univ ≤ ∑ p` (`Finset.sup'_le` as in `gm_mem_core_iff`), `∑_P worth ≤ v univ` (`gm_worth_le_v`), `le_antisymm`; then `gm_mem_core_iff`. -/
theorem gm_v_univ_eq_of_cover {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] (M : GMarket V J) {p : V × J → ℝ} (hnn : ∀ i, 0 ≤ p i)
    (hcov : ∀ t, M.worth t ≤ gpay p t) {P : Finset (V → J)} (hP : GIsMatching P) {W : ℝ}
    (hpW : ∑ i, p i = W) (hPW : ∑ t ∈ P, M.worth t = W) : M.v univ = W ∧ p ∈ M.core := by
  classical
  have hv2 : ∑ t ∈ P, M.worth t ≤ M.v univ :=
    (gm_worth_le_v M).2 P univ hP (fun t _ => Finset.subset_univ _)
  have hv1 : M.v univ ≤ ∑ i, p i := by
    unfold GMarket.v
    apply Finset.sup'_le
    intro P' hP'
    unfold gmatchingsIn at hP'
    obtain ⟨_, hPm, _⟩ := Finset.mem_filter.1 hP'
    calc ∑ t ∈ P', M.worth t ≤ ∑ t ∈ P', gpay p t := Finset.sum_le_sum fun t _ => hcov t
      _ = ∑ i ∈ P'.biUnion gmembers, p i := ((gm_sum_biUnion p).2 P' hPm).symm
      _ ≤ ∑ i, p i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hnn i
  have hv : M.v univ = W := le_antisymm (by linarith) (by linarith)
  refine ⟨hv, ?_⟩
  exact (gm_mem_core_iff M p).2 ⟨hnn, hcov, by rw [hpW, hv]⟩

end TriMarket.Gaps
