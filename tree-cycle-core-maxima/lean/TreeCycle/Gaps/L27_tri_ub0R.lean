import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L21_mem_coreR_iff
import TreeCycle.Gaps.L23_tri_core_diagR
import TreeCycle.Gaps.L24_tri_weak_equalR
import TreeCycle.Gaps.L26_tri_unmatchedR

/-!
# Gaps lemma L27: `tri_ub0R`

Group: realtri. Difficulty guess: medium. Uses: `mem_coreR_iff` (L21_mem_coreR_iff), `tri_core_diagR` (L23_tri_core_diagR), `tri_weak_equalR` (L24_tri_weak_equalR), `tri_unmatchedR` (L26_tri_unmatchedR).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L27_tri_ub0R.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Upper bounds of `prop:rho-triangle`, sector 1, over `ℝ` (real copy of `tri_ub0`).

**Proof hint.** Copy the proof of `tri_ub0` (L17); `H q (0, t)` is rational, after `simp [H]` use `push_cast`. -/
theorem tri_ub0R {q : ℕ} {p : Player (Lab q) → ℝ} (hp : p ∈ (Mq q).coreR) (t : Lab q) :
    p (0, t) ≤ (H q (0, t) : ℝ) := by
  have hnn := ((mem_coreR_iff _ p).mp hp).1
  have hdiag := tri_core_diagR hp
  have hw := tri_weak_equalR hp
  have hU := tri_unmatchedR hp
  have hsumR : ∑ k : Fin q, p (0, Lab.R k) = (q : ℝ) * p (0, Lab.L 0) := by
    rw [Finset.sum_congr rfl (fun k _ => hw.2 k)]
    simp [Finset.sum_const, Finset.card_univ]
  have hlow : ∑ k : Fin q, p (0, Lab.R k) ≤
      ∑ k : Fin q, (p (0, Lab.R k) + p (1, Lab.O k) + p (2, Lab.R k)) :=
    Finset.sum_le_sum (fun k _ => by linarith [hnn (1, Lab.O k), hnn (2, Lab.R k)])
  have hα : ((q : ℝ) + 1) * p (0, Lab.L 0) ≤ 1 := by
    unfold sumUR at hU
    have hlast := hw.1 (Fin.last q)
    linarith [hnn (2, Lab.L 0), hnn (1, Lab.L (Fin.last q))]
  rcases t with s | k | k
  · have hH : ((H q (0, Lab.L s) : ℚ) : ℝ) = 1 / ((q : ℝ) + 1) := by simp [H]
    rw [hH, hw.1 s, le_div_iff₀ (by positivity)]
    linarith
  · have hH : ((H q (0, Lab.O k) : ℚ) : ℝ) = 4 := by simp [H]
    rw [hH]
    linarith [hdiag.2.2 k, hnn (1, Lab.O k), hnn (2, Lab.O k)]
  · have hH : ((H q (0, Lab.R k) : ℚ) : ℝ) = 1 / ((q : ℝ) + 1) := by simp [H]
    rw [hH, hw.2 k, le_div_iff₀ (by positivity)]
    linarith

end TriMarket.Gaps
