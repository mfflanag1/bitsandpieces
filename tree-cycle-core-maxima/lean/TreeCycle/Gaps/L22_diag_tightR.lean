import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L21_mem_coreR_iff

/-!
# Gaps lemma L22: `diag_tightR`

Group: realtri. Difficulty guess: medium. Uses: `mem_coreR_iff` (L21_mem_coreR_iff).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L22_diag_tightR.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Lemma `lem:core`, second part, over `ℝ` (real copy of `TriMarket.Pilot.diag_tight`).

**Proof hint.** Copy the proof of `diag_tight` (`TreeCycle/Pilot/L02_diag_tight.lean`): `∑ j, payR p (j,j,j) = ∑ i, p i` (`Fintype.sum_prod_type`, `Fin.sum_univ_three`, `Finset.sum_add_distrib`) `= ∑ j, (worth (j,j,j) : ℝ)` (cast of `hT`, `push_cast`), each term `≥`; `Finset.sum_eq_sum_iff_of_le`. -/
theorem diag_tightR {J : Type*} [Fintype J] [DecidableEq J] (M : Market J)
    (hT : M.v univ = ∑ j, M.worth (j, j, j)) {p : Player J → ℝ} (hp : p ∈ M.coreR) (j : J) :
    payR p (j, j, j) = (M.worth (j, j, j) : ℝ) := by
  obtain ⟨hnn0, hcov, htot⟩ := (mem_coreR_iff M p).mp hp
  have hdiag : ∑ k : J, payR p (k, k, k) = ∑ i, p i := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [payR, Finset.sum_add_distrib]
  have hT' : (M.v univ : ℝ) = ∑ k : J, (M.worth (k, k, k) : ℝ) := by
    rw [hT, Rat.cast_sum]
  have hzero : ∑ k ∈ (univ : Finset J), (payR p (k, k, k) - (M.worth (k, k, k) : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib]
    linarith
  have hnn : ∀ k ∈ (univ : Finset J), 0 ≤ payR p (k, k, k) - (M.worth (k, k, k) : ℝ) :=
    fun k _ => sub_nonneg.mpr (hcov (k, k, k))
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero j (mem_univ j)
  linarith

end TriMarket.Gaps
