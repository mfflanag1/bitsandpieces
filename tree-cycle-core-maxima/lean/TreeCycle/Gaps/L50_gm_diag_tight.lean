import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L47_gm_mem_core_iff

/-!
# Gaps lemma L50: `gm_diag_tight`

Group: graph. Difficulty guess: medium. Uses: `gm_mem_core_iff` (L47_gm_mem_core_iff).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L50_gm_diag_tight.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Lemma `lem:core`, second part: if the diagonal matching has worth `T`, every diagonal team is tight.

**Proof hint.** `∑ j, gpay p (fun _ => j) = ∑ i, p i` (`gpay`, `Finset.sum_comm`, `Fintype.sum_prod_type`) `= v univ = ∑ j, worth (fun _ => j)`; each `gpay ≥ worth` (`gm_mem_core_iff`); `Finset.sum_eq_sum_iff_of_le`. -/
theorem gm_diag_tight {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] (M : GMarket V J) (hT : M.v univ = ∑ j, M.worth fun _ => j)
    {p : V × J → ℝ} (hp : p ∈ M.core) (j : J) :
    gpay p (fun _ => j) = M.worth fun _ => j := by
  obtain ⟨_, hw, hsum⟩ := (gm_mem_core_iff M p).1 hp
  have hD : ∑ j', gpay p (fun _ => j') = ∑ i, p i := by
    simp only [gpay]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hsumeq : ∑ j, M.worth (fun _ => j) = ∑ j, gpay p (fun _ => j) := by
    rw [← hT]
    linarith
  have hz : ∑ j, (gpay p (fun _ => j) - M.worth (fun _ => j)) = 0 := by
    rw [Finset.sum_sub_distrib, hsumeq, sub_self]
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sub_nonneg.2 (hw (fun _ => j)))).1 hz j (Finset.mem_univ j)
  linarith

end TriMarket.Gaps
