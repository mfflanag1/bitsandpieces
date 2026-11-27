import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L01: `coreOf_isCompact`

Group: realgen. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L01_coreOf_isCompact.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- The core of a real game with `v ≥ 0` is compact (paper l. 300: "The core is a nonempty compact convex set").

**Proof hint.** Show `coreOf v ⊆ Set.Icc 0 (fun _ => v univ)`: `p i ≥ v {i} ≥ 0` (`Finset.sum_singleton`), and `p i ≤ ∑ j, p j = v univ` because all other terms are `≥ 0` (`Finset.single_le_sum`). Closedness: `coreOf v = {p | ∑ i, p i = v univ} ∩ ⋂ S, {p | v S ≤ ∑ i ∈ S, p i}`; use `isClosed_eq`, `isClosed_le`, `continuous_finset_sum` with `continuous_apply`, `isClosed_iInter`. Conclude with `isCompact_Icc.of_isClosed_subset`. -/
theorem coreOf_isCompact {ι : Type*} [Fintype ι] (v : Finset ι → ℝ) (hv : ∀ S, 0 ≤ v S) :
    IsCompact (coreOf v) := by
  have hnn : ∀ p ∈ coreOf v, ∀ j, 0 ≤ p j := by
    intro p hp j
    have h1 := hp.2 {j}
    rw [Finset.sum_singleton] at h1
    exact le_trans (hv {j}) h1
  have hsub : coreOf v ⊆ Set.Icc 0 (fun _ => v univ) := by
    intro p hp
    refine ⟨fun i => hnn p hp i, fun i => ?_⟩
    show p i ≤ v univ
    rw [← hp.1]
    exact Finset.single_le_sum (fun j _ => hnn p hp j) (Finset.mem_univ i)
  have hEq : coreOf v = {p : ι → ℝ | ∑ i, p i = v univ} ∩
      ⋂ S : Finset ι, {p : ι → ℝ | v S ≤ ∑ i ∈ S, p i} := by
    ext p
    simp [coreOf]
  have hclosed : IsClosed (coreOf v) := by
    rw [hEq]
    refine IsClosed.inter (isClosed_eq ?_ continuous_const)
      (isClosed_iInter fun S => isClosed_le continuous_const ?_)
    · exact continuous_finset_sum _ fun i _ => continuous_apply i
    · exact continuous_finset_sum _ fun i _ => continuous_apply i
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

end TriMarket.Gaps
